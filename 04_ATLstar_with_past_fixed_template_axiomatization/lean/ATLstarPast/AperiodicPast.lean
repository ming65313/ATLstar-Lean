import ATLstarPast.OriginAndPastState
import ATLstarPast.TruthAndOrigComplete

/-!
# Finite Aperiodic Semigroups & DFAs to Pure-Past LTL (`AperiodicPast.lean`)

We formalize Wilke's theorem for finite aperiodic semigroups over finite alphabets:
every language of nonempty finite prefixes recognized by a finite aperiodic semigroup
(and hence every state-reachability predicate of a finite deterministic transition
system with aperiodic transition semigroup) is definable by a pure-past LTL formula.

Main exports:
- `FinSemigroup`, `PastForm`, `wilke_semigroup`: Wilke's induction on `(S.size, m)`.
- `AperiodicDFA`: finite deterministic transition system with aperiodic transition semigroup.
- `aperiodic_dfa_past_form` / `aperiodic_dfa_purePast`: state reachability as `LinearWords.PurePast`.
- `purePastToTest`: converts any bounded `LinearWords.PurePast` formula into a `HistoryTests.Test n`
  whose leaves all lie in a nonempty `inputs : List (Formula.State n)`.
-/

namespace ATLstarPast.AperiodicPast

open Expr BooleanReasoning LinearCompleteness LinearWords OriginAndPastState HistoryTests

/-! ### 1. Finite Pure-Past LTL over an abstract alphabet `α` -/

inductive PastForm (α : Type) where
  | letter (a : α)
  | bot
  | neg (f : PastForm α)
  | conj (f g : PastForm α)
  | prev (f : PastForm α)
  | since (f g : PastForm α)

namespace PastForm

def top {α : Type} : PastForm α := .neg .bot
def disj {α : Type} (f g : PastForm α) : PastForm α := .neg (.conj (.neg f) (.neg g))
def imp {α : Type} (f g : PastForm α) : PastForm α := disj (.neg f) g

def orList {α : Type} : List (PastForm α) → PastForm α
  | [] => .bot
  | f :: fs => disj f (orList fs)

def pholds {α : Type} (w : Nat → α) : PastForm α → Nat → Prop
  | .letter a, k => w k = a
  | .bot, _ => False
  | .neg f, k => ¬ pholds w f k
  | .conj f g, k => pholds w f k ∧ pholds w g k
  | .prev f, k => 0 < k ∧ pholds w f (k - 1)
  | .since f g, k => ∃ j, j ≤ k ∧ pholds w g j ∧ ∀ i, j < i → i ≤ k → pholds w f i

@[simp] theorem pholds_top {α : Type} (w : Nat → α) (k : Nat) : pholds w top k ↔ True := by
  simp [top, pholds]

@[simp] theorem pholds_disj {α : Type} (w : Nat → α) (f g : PastForm α) (k : Nat) :
    pholds w (disj f g) k ↔ pholds w f k ∨ pholds w g k := by
  simp only [disj, pholds]
  by_cases hf : pholds w f k <;> by_cases hg : pholds w g k <;> simp [hf, hg]

@[simp] theorem pholds_imp {α : Type} (w : Nat → α) (f g : PastForm α) (k : Nat) :
    pholds w (imp f g) k ↔ (pholds w f k → pholds w g k) := by
  simp only [imp, pholds_disj, pholds]
  by_cases hf : pholds w f k <;> by_cases hg : pholds w g k <;> simp [hf, hg]

@[simp] theorem pholds_orList {α : Type} (w : Nat → α) (fs : List (PastForm α)) (k : Nat) :
    pholds w (orList fs) k ↔ ∃ f ∈ fs, pholds w f k := by
  induction fs with
  | nil => simp [orList, pholds]
  | cons f fs ih =>
    simp only [orList, pholds_disj, ih, List.mem_cons]
    constructor
    · rintro (hf | ⟨g, hg, hgk⟩)
      · exact ⟨f, Or.inl rfl, hf⟩
      · exact ⟨g, Or.inr hg, hgk⟩
    · rintro ⟨g, rfl | hg, hgk⟩
      · exact Or.inl hgk
      · exact Or.inr ⟨g, hg, hgk⟩

/-- `alwaysPast f` holds at `k` iff `f` holds at every `j ≤ k`. -/
def alwaysPast {α : Type} (f : PastForm α) : PastForm α :=
  .neg (.since top (.neg f))

/-- `eventuallyPast f` holds at `k` iff `f` holds at some `j ≤ k`. -/
def eventuallyPast {α : Type} (f : PastForm α) : PastForm α :=
  .since top f

/-- `atZero` holds at `k` iff `k = 0`. -/
def atZero {α : Type} : PastForm α := .neg (.prev top)

/-- `startsWith f` holds at `k` iff `f` holds at position `0`. -/
def startsWith {α : Type} (f : PastForm α) : PastForm α :=
  .since top (.conj f atZero)

@[simp] theorem pholds_eventuallyPast {α : Type} (w : Nat → α) (f : PastForm α) (k : Nat) :
    pholds w (eventuallyPast f) k ↔ ∃ j, j ≤ k ∧ pholds w f j := by
  simp only [eventuallyPast, pholds, pholds_top]
  constructor
  · rintro ⟨j, hj, hfj, _⟩; exact ⟨j, hj, hfj⟩
  · rintro ⟨j, hj, hfj⟩; exact ⟨j, hj, hfj, fun _ _ _ => trivial⟩

@[simp] theorem pholds_alwaysPast {α : Type} (w : Nat → α) (f : PastForm α) (k : Nat) :
    pholds w (alwaysPast f) k ↔ ∀ j, j ≤ k → pholds w f j := by
  classical
  simp only [alwaysPast, pholds, pholds_top]
  constructor
  · intro h j hj
    exact Classical.byContradiction (fun hnf => h ⟨j, hj, hnf, fun _ _ _ => trivial⟩)
  · rintro h ⟨j, hj, hnf, _⟩
    exact hnf (h j hj)

@[simp] theorem pholds_atZero {α : Type} (w : Nat → α) (k : Nat) :
    pholds w atZero k ↔ k = 0 := by
  simp only [atZero, pholds, pholds_top, and_true]
  omega

@[simp] theorem pholds_startsWith {α : Type} (w : Nat → α) (f : PastForm α) (k : Nat) :
    pholds w (startsWith f) k ↔ pholds w f 0 := by
  simp only [startsWith, pholds, pholds_atZero, pholds_top]
  constructor
  · rintro ⟨j, _, ⟨hfj, rfl⟩, _⟩; exact hfj
  · intro hf0; exact ⟨0, Nat.zero_le k, ⟨hf0, rfl⟩, fun _ _ _ => trivial⟩

/-- Prefix congruence: `pholds w f k` depends only on `w 0, ..., w k`. -/
theorem pholds_prefix_eq {α : Type} {w v : Nat → α} (f : PastForm α) :
    ∀ k, (∀ j, j ≤ k → w j = v j) → (pholds w f k ↔ pholds v f k) := by
  induction f with
  | letter a => intro k h; simp only [pholds, h k (Nat.le_refl _)]
  | bot => intro _ _; exact Iff.rfl
  | neg f ih => intro k h; exact not_congr (ih k h)
  | conj f g ia ib => intro k h; exact and_congr (ia k h) (ib k h)
  | prev f ih =>
    intro k h
    exact and_congr Iff.rfl (ih (k - 1) (fun j hj => h j (by omega)))
  | since f g ia ib =>
    intro k h
    simp only [pholds]
    constructor
    · rintro ⟨j, hj, hg, hf⟩
      exact ⟨j, hj, (ib j (fun i hi => h i (Nat.le_trans hi hj))).mp hg,
        fun i hi1 hi2 => (ia i (fun u hu => h u (Nat.le_trans hu hi2))).mp (hf i hi1 hi2)⟩
    · rintro ⟨j, hj, hg, hf⟩
      exact ⟨j, hj, (ib j (fun i hi => h i (Nat.le_trans hi hj))).mpr hg,
        fun i hi1 hi2 => (ia i (fun u hu => h u (Nat.le_trans hu hi2))).mpr (hf i hi1 hi2)⟩

/-! ### 2. Relativization to a subsequence of active positions `P` -/

/-- Relativize a pure-past formula over `β` to the subsequence of positions where `P` holds,
    reading letter `b` via `φ b`. -/
def relativize {α β : Type} (P : PastForm α) (φ : β → PastForm α) : PastForm β → PastForm α
  | .letter b => φ b
  | .bot => .bot
  | .neg f => .neg (relativize P φ f)
  | .conj f g => .conj (relativize P φ f) (relativize P φ g)
  | .prev f => .prev (.since (.neg P) (.conj P (relativize P φ f)))
  | .since f g => .since (imp P (relativize P φ f)) (.conj P (relativize P φ g))

/-- Correctness of `relativize`: given a strictly increasing list `pos` of ALL `P`-positions in `0..k`,
    and a word `v : Nat → β` matching `φ` at every `pos[r]`, `relativize P φ f` holds at `pos[r]`
    iff `f` holds at `r` on `v`. -/
theorem relativize_correct {α β : Type} (w : Nat → α) (P : PastForm α) (φ : β → PastForm α)
    (k : Nat) (pos : List Nat)
    (hSorted : ∀ r1 r2 (h1 : r1 < pos.length) (h2 : r2 < pos.length), r1 < r2 → pos[r1] < pos[r2])
    (hMem : ∀ i, i ≤ k → (pholds w P i ↔ i ∈ pos))
    (hLe : ∀ i ∈ pos, i ≤ k)
    (v : Nat → β)
    (hRead : ∀ (r : Nat) (hr : r < pos.length) (b : β), pholds w (φ b) pos[r] ↔ v r = b)
    (f : PastForm β) :
    ∀ (r : Nat) (hr : r < pos.length),
      pholds w (relativize P φ f) pos[r] ↔ pholds v f r := by
  have hMono : ∀ r1 r2 (h1 : r1 < pos.length) (h2 : r2 < pos.length),
      r1 ≤ r2 ↔ pos[r1] ≤ pos[r2] := by
    intro r1 r2 h1 h2
    constructor
    · intro hle
      by_cases hEq : r1 = r2
      · subst hEq; exact Nat.le_refl _
      · exact Nat.le_of_lt (hSorted r1 r2 h1 h2 (by omega))
    · intro hle
      by_cases hgt : r2 < r1
      · have := hSorted r2 r1 h2 h1 hgt; omega
      · omega
  have hStrict : ∀ r1 r2 (h1 : r1 < pos.length) (h2 : r2 < pos.length),
      r1 < r2 ↔ pos[r1] < pos[r2] := by
    intro r1 r2 h1 h2
    constructor
    · exact hSorted r1 r2 h1 h2
    · intro hlt
      by_cases hge : r2 ≤ r1
      · have := (hMono r2 r1 h2 h1).mp hge; omega
      · omega
  induction f with
  | letter b =>
    intro r hr
    exact hRead r hr b
  | bot =>
    intro _ _; exact Iff.rfl
  | neg f ih =>
    intro r hr; exact not_congr (ih r hr)
  | conj f g ia ib =>
    intro r hr; exact and_congr (ia r hr) (ib r hr)
  | prev f ih =>
    intro r hr
    simp only [relativize, pholds]
    constructor
    · rintro ⟨hPos, j, hj, ⟨hPj, hfj⟩, hBetween⟩
      have hjk : j ≤ k := Nat.le_trans (by omega) (hLe pos[r] (List.getElem_mem hr))
      have hjMem : j ∈ pos := (hMem j hjk).mp hPj
      obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem hjMem
      have hr'lt : r' < r := (hStrict r' r hr' hr).mpr (by omega)
      have hrEq : r' = r - 1 := by
        by_cases hlt : r' + 1 < r
        · exfalso
          have hMid1 : pos[r'] < pos[r' + 1] := hSorted r' (r' + 1) hr' (by omega) (by omega)
          have hMid2 : pos[r' + 1] < pos[r] := hSorted (r' + 1) r (by omega) hr hlt
          have hPMid : pholds w P pos[r' + 1] :=
            (hMem _ (hLe _ (List.getElem_mem (by omega)))).mpr (List.getElem_mem (by omega))
          exact hBetween pos[r' + 1] hMid1 (by omega) hPMid
        · omega
      subst hrEq
      exact ⟨by omega, (ih (r - 1) hr').mp hfj⟩
    · rintro ⟨hrPos, hfr⟩
      have hr1 : r - 1 < pos.length := by omega
      have hLt : pos[r - 1] < pos[r] := hSorted (r - 1) r hr1 hr (by omega)
      refine ⟨by omega, pos[r - 1], by omega,
        ⟨(hMem _ (hLe _ (List.getElem_mem hr1))).mpr (List.getElem_mem hr1), (ih (r - 1) hr1).mpr hfr⟩,
        fun i hi1 hi2 hPi => ?_⟩
      have hik : i ≤ k := Nat.le_trans (by omega) (hLe _ (List.getElem_mem hr))
      obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem ((hMem i hik).mp hPi)
      have h1 : r - 1 < r' := (hStrict (r - 1) r' hr1 hr').mpr hi1
      have h2 : r' < r := (hStrict r' r hr' hr).mpr (by omega)
      omega
  | since f g ia ib =>
    intro r hr
    simp only [relativize, pholds, pholds_imp]
    constructor
    · rintro ⟨j, hj, ⟨hPj, hgj⟩, hMid⟩
      have hjk : j ≤ k := Nat.le_trans hj (hLe _ (List.getElem_mem hr))
      obtain ⟨r', hr', rfl⟩ := List.getElem_of_mem ((hMem j hjk).mp hPj)
      refine ⟨r', (hMono r' r hr' hr).mpr hj, (ib r' hr').mp hgj, fun m hm1 hm2 => ?_⟩
      have hmlt : m < pos.length := by omega
      have h1 : pos[r'] < pos[m] := hSorted r' m hr' hmlt hm1
      have h2 : pos[m] ≤ pos[r] := (hMono m r hmlt hr).mp hm2
      have hPm : pholds w P pos[m] := (hMem _ (hLe _ (List.getElem_mem hmlt))).mpr (List.getElem_mem hmlt)
      exact (ia m hmlt).mp (hMid pos[m] h1 h2 hPm)
    · rintro ⟨r', hr'le, hgr', hMid⟩
      have hr'lt : r' < pos.length := by omega
      refine ⟨pos[r'], (hMono r' r hr'lt hr).mp hr'le,
        ⟨(hMem _ (hLe _ (List.getElem_mem hr'lt))).mpr (List.getElem_mem hr'lt), (ib r' hr'lt).mpr hgr'⟩,
        fun i hi1 hi2 hPi => ?_⟩
      have hik : i ≤ k := Nat.le_trans hi2 (hLe _ (List.getElem_mem hr))
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ((hMem i hik).mp hPi)
      have hm1 : r' < m := (hStrict r' m hr'lt hm).mpr hi1
      have hm2 : m ≤ r := (hMono m r hm hr).mpr hi2
      exact (ia m hm).mpr (hMid m hm1 hm2)

/-- Restrict a pure-past formula over `Fin m'` to the contiguous `B`-block ending at `j`
    (stopping at the first position where `B_guard` fails). -/
def inBlock {m' : Nat} (B_guard : PastForm (Fin (m' + 1))) :
    PastForm (Fin m') → PastForm (Fin (m' + 1))
  | .letter b => .letter b.castSucc
  | .bot => .bot
  | .neg f => .neg (inBlock B_guard f)
  | .conj f g => .conj (inBlock B_guard f) (inBlock B_guard g)
  | .prev f => .prev (.conj B_guard (inBlock B_guard f))
  | .since f g => .since (.conj B_guard (inBlock B_guard f)) (.conj B_guard (inBlock B_guard g))

theorem inBlock_correct {m' : Nat} (w : Nat → Fin (m' + 1)) (B_guard : PastForm (Fin (m' + 1)))
    (first last : Nat) (hFirstLe : first ≤ last)
    (hOn : ∀ i, first ≤ i → i ≤ last → pholds w B_guard i)
    (hBdry : 0 < first → ¬ pholds w B_guard (first - 1))
    (v : Nat → Fin m')
    (hMatch : ∀ t, first + t ≤ last → w (first + t) = (v t).castSucc)
    (f : PastForm (Fin m')) :
    ∀ t, first + t ≤ last →
      (pholds w (inBlock B_guard f) (first + t) ↔ pholds v f t) := by
  induction f with
  | letter b =>
    intro t ht
    simp only [inBlock, pholds, hMatch t ht]
    exact ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => congrArg Fin.castSucc h⟩
  | bot => intro _ _; exact Iff.rfl
  | neg f ih => intro t ht; exact not_congr (ih t ht)
  | conj f g ia ib => intro t ht; exact and_congr (ia t ht) (ib t ht)
  | prev f ih =>
    intro t ht
    simp only [inBlock, pholds]
    constructor
    · rintro ⟨hPos, hGuard, hPrev⟩
      have htPos : 0 < t := by
        by_cases ht0 : t = 0
        · subst ht0
          simp only [Nat.add_zero] at hPos hGuard
          exact (hBdry hPos hGuard).elim
        · omega
      have hEq : first + t - 1 = first + (t - 1) := by omega
      rw [hEq] at hPrev
      exact ⟨htPos, (ih (t - 1) (by omega)).mp hPrev⟩
    · rintro ⟨htPos, hPrev⟩
      have hEq : first + t - 1 = first + (t - 1) := by omega
      refine ⟨by omega, ?_, ?_⟩
      · rw [hEq]; exact hOn _ (by omega) (by omega)
      · rw [hEq]; exact (ih (t - 1) (by omega)).mpr hPrev
  | since f g ia ib =>
    intro t ht
    simp only [inBlock, pholds]
    constructor
    · rintro ⟨j, hj, ⟨hGj, hgj⟩, hMid⟩
      have hFirstLeJ : first ≤ j := by
        by_cases hle : first ≤ j
        · exact hle
        · have hPos : 0 < first := by omega
          by_cases hEq : j = first - 1
          · exact (hBdry hPos (hEq ▸ hGj)).elim
          · exact (hBdry hPos (hMid (first - 1) (by omega) (by omega)).1).elim
      have hjEq : j = first + (j - first) := by omega
      refine ⟨j - first, by omega, (ib (j - first) (by omega)).mp (hjEq ▸ hgj), fun i hi1 hi2 => ?_⟩
      exact (ia i (by omega)).mp (hMid (first + i) (by omega) (by omega)).2
    · rintro ⟨r, hr, hgr, hMid⟩
      refine ⟨first + r, by omega, ⟨hOn _ (by omega) (by omega), (ib r (by omega)).mpr hgr⟩, fun i hi1 hi2 => ?_⟩
      have hiEq : i = first + (i - first) := by omega
      refine ⟨hOn i (by omega) (by omega), ?_⟩
      rw [hiEq]
      exact (ia (i - first) (by omega)).mpr (hMid (i - first) (by omega) (by omega))

end PastForm

/-! ### 3. Finite List & Aperiodic Semigroup Helpers -/

/-- Simple `DecidableEq`-based deduplication (no `[BEq]` mismatch). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then dedup t else a :: dedup t

theorem mem_dedup {α : Type} [DecidableEq α] {xs : List α} {x : α} :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons a t ih =>
    unfold dedup
    split
    · rename_i ha
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun hEq => hEq ▸ ha) id⟩
    · simp only [List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    unfold dedup
    split
    · exact ih
    · rename_i hna
      rw [List.nodup_cons]
      exact ⟨fun h => hna (mem_dedup.mp h), ih⟩

theorem filter_ne_length_lt {α : Type} [DecidableEq α] {xs : List α} {x : α} (hx : x ∈ xs) :
    (xs.filter (fun z => decide (z ≠ x))).length < xs.length := by
  induction xs with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hax : a = x
    · have hF : decide (a ≠ x) = false := decide_eq_false (fun h => h hax)
      rw [hF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := List.length_filter_le (fun z => decide (z ≠ x)) t; omega
    · have hT : decide (a ≠ x) = true := decide_eq_true hax
      rw [hT]; simp only [↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact (hax rfl).elim
      · have := ih ht; omega

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {A B : List α}
    (hNd : A.Nodup) (hSub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hNd
    have haB : a ∈ B := hSub a List.mem_cons_self
    let B' := B.filter (fun z => decide (z ≠ a))
    have hSub' : ∀ z ∈ t, z ∈ B' := fun z hz =>
      List.mem_filter.mpr ⟨hSub z (List.mem_cons_of_mem _ hz), decide_eq_true (fun hEq => hNd.1 (hEq ▸ hz))⟩
    have h1 := ih hNd.2 hSub'
    have h2 : B'.length < B.length := filter_ne_length_lt haB
    simp only [List.length_cons]
    omega

/-- Function iteration (pure stdlib). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iter f k x)

/-- `pow mul x k` computes `x^{k+1}` in a semigroup without identity. -/
def sgPow {α : Type} (mul : α → α → α) (x : α) : Nat → α
  | 0 => x
  | k + 1 => mul (sgPow mul x k) x

theorem sgPow_add {α : Type} {mul : α → α → α}
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (x : α) :
    ∀ a b, mul (sgPow mul x a) (sgPow mul x b) = sgPow mul x (a + b + 1) := by
  intro a b
  induction b with
  | zero => rfl
  | succ b ih =>
    change mul (sgPow mul x a) (mul (sgPow mul x b) x) = mul (sgPow mul x (a + b + 1)) x
    rw [← assoc, ih]

theorem sgPow_comm_step {α : Type} {mul : α → α → α}
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (x : α) :
    ∀ k, mul x (sgPow mul x k) = sgPow mul x (k + 1) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change mul x (mul (sgPow mul x k) x) = mul (sgPow mul x (k + 1)) x
    rw [← assoc, ih]

structure FinSemigroup where
  size : Nat
  size_pos : 0 < size
  mul : Fin size → Fin size → Fin size
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  aperiodic : ∃ N : Nat, ∀ x : Fin size, sgPow mul x (N + 1) = sgPow mul x N

namespace FinSemigroup

theorem sgPow_ge_eq (S : FinSemigroup) {N : Nat}
    (hAp : ∀ x : Fin S.size, sgPow S.mul x (N + 1) = sgPow S.mul x N)
    (x : Fin S.size) : ∀ k, N ≤ k → sgPow S.mul x k = sgPow S.mul x N := by
  intro k hk
  induction k with
  | zero =>
    have hN : N = 0 := by omega
    subst hN
    rfl
  | succ k ih =>
    by_cases hEq : N = k + 1
    · rw [hEq]
    · have hle : N ≤ k := by omega
      change S.mul (sgPow S.mul x k) x = sgPow S.mul x N
      rw [ih hle]
      exact hAp x

/-- Evaluate the nonempty prefix `w[0..k]` in `S` via homomorphism `h`. -/
def evalPrefix (S : FinSemigroup) {α : Type} (h : α → Fin S.size) (w : Nat → α) : Nat → Fin S.size
  | 0 => h (w 0)
  | k + 1 => S.mul (evalPrefix S h w k) (h (w (k + 1)))

/-- Evaluate a nonempty segment `w[first..last]` (assuming `first ≤ last`). -/
def evalSeg (S : FinSemigroup) {α : Type} (h : α → Fin S.size) (w : Nat → α)
    (first : Nat) : Nat → Fin S.size
  | 0 => h (w first)
  | d + 1 => S.mul (evalSeg S h w first d) (h (w (first + d + 1)))

theorem evalSeg_zero_eq_evalPrefix (S : FinSemigroup) {α : Type} (h : α → Fin S.size)
    (w : Nat → α) (k : Nat) :
    evalSeg S h w 0 k = evalPrefix S h w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evalSeg, evalPrefix, Nat.zero_add, ih]

theorem evalSeg_shift (S : FinSemigroup) {α : Type} (h : α → Fin S.size)
    (w : Nat → α) (first d : Nat) :
    evalSeg S h w first d = evalPrefix S h (fun t => w (first + t)) d := by
  induction d with
  | zero => simp [evalSeg, evalPrefix]
  | succ d ih =>
    simp only [evalSeg, evalPrefix, ih, Nat.add_assoc]

theorem evalSeg_split (S : FinSemigroup) {α : Type} (h : α → Fin S.size)
    (w : Nat → α) (first d1 d2 : Nat) :
    evalSeg S h w first (d1 + d2 + 1) =
      S.mul (evalSeg S h w first d1) (evalSeg S h w (first + d1 + 1) d2) := by
  induction d2 with
  | zero => rfl
  | succ d2 ih =>
    change S.mul (evalSeg S h w first (d1 + d2 + 1)) (h (w (first + (d1 + d2 + 1) + 1))) =
      S.mul (evalSeg S h w first d1) (S.mul (evalSeg S h w (first + d1 + 1) d2) (h (w (first + d1 + 1 + d2 + 1))))
    rw [ih, S.mul_assoc, show first + (d1 + d2 + 1) + 1 = first + d1 + 1 + d2 + 1 by omega]

theorem evalSeg_const (S : FinSemigroup) {α : Type} (h : α → Fin S.size)
    (w : Nat → α) (a : α) (first d : Nat)
    (hAll : ∀ i, first ≤ i → i ≤ first + d → w i = a) :
    evalSeg S h w first d = sgPow S.mul (h a) d := by
  induction d with
  | zero =>
    simp [evalSeg, sgPow, hAll first (Nat.le_refl _) (Nat.le_refl _)]
  | succ d ih =>
    simp only [evalSeg, sgPow]
    rw [ih (fun i hi1 hi2 => hAll i hi1 (by omega)), hAll (first + d + 1) (by omega) (by omega)]

/-- Evaluate a nonempty list of elements in `S`. -/
def evalList (S : FinSemigroup) : (xs : List (Fin S.size)) → xs ≠ [] → Fin S.size
  | [x], _ => x
  | x :: y :: rest, _ => S.mul x (evalList S (y :: rest) (by simp))

theorem evalList_append (S : FinSemigroup) (xs ys : List (Fin S.size))
    (hx : xs ≠ []) (hy : ys ≠ []) :
    evalList S (xs ++ ys) (by simp [hx]) = S.mul (evalList S xs hx) (evalList S ys hy) := by
  induction xs with
  | nil => exact (hx rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact (hy rfl).elim
      | cons b ys' => rfl
    | cons b rest' =>
      change S.mul a (evalList S ((b :: rest') ++ ys) (by simp)) =
        S.mul (S.mul a (evalList S (b :: rest') (by simp))) (evalList S ys hy)
      rw [ih (by simp), S.mul_assoc]

theorem evalList_snoc (S : FinSemigroup) (xs : List (Fin S.size)) (hx : xs ≠ []) (y : Fin S.size) :
    evalList S (xs ++ [y]) (by simp [hx]) = S.mul (evalList S xs hx) y :=
  evalList_append S xs [y] hx (by simp)

/-- Pigeonhole on `Fin n`: a surjective map `f : Fin n → Fin n` is injective. -/
theorem fin_inj_of_surj {n : Nat} {f : Fin n → Fin n}
    (hSurj : ∀ y : Fin n, ∃ x : Fin n, f x = y) :
    ∀ x1 x2 : Fin n, f x1 = f x2 → x1 = x2 := by
  intro x1 x2 hEq
  refine Classical.byContradiction (fun hne => ?_)
  let L := (List.finRange n).filter (fun z => decide (z ≠ x2))
  have hLenLt : L.length < n := by
    have := filter_ne_length_lt (List.mem_finRange x2)
    simpa [L, List.length_finRange] using this
  have hCov : ∀ y ∈ List.finRange n, y ∈ L.map f := by
    intro y _
    obtain ⟨x, rfl⟩ := hSurj y
    by_cases hx2 : x = x2
    · refine List.mem_map.mpr ⟨x1, List.mem_filter.mpr ⟨List.mem_finRange x1, decide_eq_true hne⟩, ?_⟩
      rw [hx2, hEq]
    · exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx2⟩, rfl⟩
  have hSubLen : (List.finRange n).length ≤ (L.map f).length :=
    nodup_length_le_of_subset (List.nodup_finRange n) hCov
  simp only [List.length_finRange, List.length_map] at hSubLen
  omega

/-- If right multiplication by `e` is surjective in a finite aperiodic semigroup `S`,
    then `e` is a right identity (`∀ x, S.mul x e = x`). -/
theorem right_id_of_surj_mul (S : FinSemigroup) (e : Fin S.size)
    (hSurj : ∀ y : Fin S.size, ∃ x : Fin S.size, S.mul x e = y) :
    ∀ x : Fin S.size, S.mul x e = x := by
  have hInj : ∀ x1 x2, S.mul x1 e = S.mul x2 e → x1 = x2 := fin_inj_of_surj hSurj
  obtain ⟨N, hAp⟩ := S.aperiodic
  have hCancel : ∀ k (x : Fin S.size), S.mul x (sgPow S.mul e (k + 1)) = S.mul x (sgPow S.mul e k) →
      S.mul x e = x := by
    intro k
    induction k with
    | zero =>
      intro x hEq
      have h1 : S.mul (S.mul x e) e = S.mul x e := by simpa [sgPow, S.mul_assoc] using hEq
      exact hInj (S.mul x e) x h1
    | succ k ih =>
      intro x hEq
      have h1 : S.mul (S.mul x (sgPow S.mul e (k + 1))) e = S.mul (S.mul x (sgPow S.mul e k)) e := by
        simpa [sgPow, S.mul_assoc] using hEq
      exact ih x (hInj _ _ h1)
  intro x
  exact hCancel N x (by rw [hAp e])

/-- List membership lookup returning a `Fin L.length` index. -/
private def indexOfMem {α : Type} [DecidableEq α] : (L : List α) → (x : α) → x ∈ L → Fin L.length
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: t, x, h =>
    if hEq : a = x then ⟨0, Nat.zero_lt_succ _⟩
    else
      let idx := indexOfMem t x (by
        rcases List.mem_cons.mp h with rfl | ht
        · exact (hEq rfl).elim
        · exact ht)
      ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

private theorem indexOfMem_getElem {α : Type} [DecidableEq α] :
    ∀ (L : List α) (x : α) (h : x ∈ L), L[(indexOfMem L x h).val] = x
  | [], _, h => False.elim (List.not_mem_nil h)
  | a :: t, x, h => by
    unfold indexOfMem
    split
    · rename_i hEq; exact hEq
    · exact indexOfMem_getElem t x _

private theorem indexOfMem_getElem_fin {α : Type} [DecidableEq α]
    (L : List α) (x : α) (h : x ∈ L) : L[indexOfMem L x h] = x :=
  indexOfMem_getElem L x h

private theorem getElem_inj_of_nodup {α : Type} {L : List α} (hNd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length) (hEq : L[i] = L[j]) : i = j := by
  induction L generalizing i j with
  | nil => cases hi
  | cons a t ih =>
    rw [List.nodup_cons] at hNd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        apply hNd.1
        have : a = t[j]'(Nat.lt_of_succ_lt_succ hj) := hEq
        rw [this]; exact List.getElem_mem _
    | succ i =>
      cases j with
      | zero =>
        exfalso
        apply hNd.1
        have : t[i]'(Nat.lt_of_succ_lt_succ hi) = a := hEq
        rw [← this]; exact List.getElem_mem _
      | succ j =>
        exact congrArg Nat.succ (ih hNd.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hEq)

private theorem nodup_length_lt_of_missing {n : Nat} {L : List (Fin n)} (hNd : L.Nodup)
    {x0 : Fin n} (hMiss : x0 ∉ L) : L.length < n := by
  have hSub : ∀ z ∈ L, z ∈ (List.finRange n).filter (fun z => decide (z ≠ x0)) := fun z hz =>
    List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (fun hEq => hMiss (hEq ▸ hz))⟩
  have hLe := nodup_length_le_of_subset hNd hSub
  have hLt := filter_ne_length_lt (List.mem_finRange x0)
  rw [List.length_finRange] at hLt
  omega

/-- Subsemigroup of `S` defined by a nonempty `Nodup` list `elems` closed under `S.mul`. -/
def subSemigroup (S : FinSemigroup) (elems : List (Fin S.size))
    (hNd : elems.Nodup) (hNe : elems ≠ [])
    (hClosed : ∀ x ∈ elems, ∀ y ∈ elems, S.mul x y ∈ elems) : FinSemigroup :=
  let mulSub : Fin elems.length → Fin elems.length → Fin elems.length :=
    fun i j => indexOfMem elems (S.mul elems[i] elems[j])
      (hClosed elems[i] (List.getElem_mem i.isLt) elems[j] (List.getElem_mem j.isLt))
  have hMulSub : ∀ i j, elems[mulSub i j] = S.mul elems[i] elems[j] := fun i j =>
    indexOfMem_getElem_fin elems _ _
  { size := elems.length
    size_pos := List.length_pos_iff.mpr hNe
    mul := mulSub
    mul_assoc := fun x y z => by
      apply Fin.ext
      apply getElem_inj_of_nodup hNd
      change elems[mulSub (mulSub x y) z] = elems[mulSub x (mulSub y z)]
      rw [hMulSub, hMulSub, hMulSub, hMulSub, S.mul_assoc]
    aperiodic := by
      obtain ⟨N, hAp⟩ := S.aperiodic
      refine ⟨N, fun x => ?_⟩
      have hPow : ∀ k, elems[sgPow mulSub x k] = sgPow S.mul elems[x] k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change elems[mulSub (sgPow mulSub x k) x] = S.mul (sgPow S.mul elems[x] k) elems[x]
          rw [hMulSub, ih]
      apply Fin.ext
      apply getElem_inj_of_nodup hNd
      exact (hPow (N + 1)).trans ((hAp elems[x]).trans (hPow N).symm) }

theorem subSemigroup_evalPrefix (S : FinSemigroup) (elems : List (Fin S.size))
    (hNd : elems.Nodup) (hNe : elems ≠ [])
    (hClosed : ∀ x ∈ elems, ∀ y ∈ elems, S.mul x y ∈ elems)
    (v : Nat → Fin elems.length) (r : Nat) :
    elems[(evalPrefix (subSemigroup S elems hNd hNe hClosed) id v r).val]'(evalPrefix (subSemigroup S elems hNd hNe hClosed) id v r).isLt =
      evalPrefix S (fun i : Fin elems.length => elems[i]) v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let T := subSemigroup S elems hNd hNe hClosed
    have h1 : elems[(evalPrefix T id v (r + 1)).val]'(evalPrefix T id v (r + 1)).isLt =
        S.mul (elems[(evalPrefix T id v r).val]'(evalPrefix T id v r).isLt) elems[(v (r + 1)).val] :=
      indexOfMem_getElem elems _ _
    exact h1.trans (by rw [ih]; rfl)

end FinSemigroup

/-! ### 4. Helper Pure-Past Formulas for Run-Lengths and Subsequence Positions -/

section WilkeHelpers
open PastForm FinSemigroup

/-- `runLenGE a d` holds at `k` iff the trailing run of `a`'s ending at `k` has length `≥ d`.
    (For `d = 0`, always `top`.) -/
private def runLenGE {α : Type} (a : α) : Nat → PastForm α
  | 0 => top
  | 1 => .letter a
  | d + 2 => .conj (.letter a) (.prev (runLenGE a (d + 1)))

private theorem pholds_runLenGE {α : Type} (w : Nat → α) (a : α) :
    ∀ d k, pholds w (runLenGE a d) k ↔
      d ≤ k + 1 ∧ ∀ i, k + 1 - d ≤ i → i ≤ k → w i = a := by
  intro d
  induction d with
  | zero =>
    intro k
    simp only [runLenGE, pholds_top, Nat.zero_le, true_and]
    exact ⟨fun _ i hi1 hi2 => by omega, fun _ => trivial⟩
  | succ d ih =>
    cases d with
    | zero =>
      intro k
      simp only [runLenGE, pholds]
      constructor
      · intro h
        refine ⟨by omega, fun i hi1 hi2 => ?_⟩
        have hEq : i = k := by omega
        rw [hEq]; exact h
      · intro h; exact h.2 k (by omega) (Nat.le_refl _)
    | succ d' =>
      intro k
      change (w k = a ∧ 0 < k ∧ pholds w (runLenGE a (d' + 1)) (k - 1)) ↔ _
      rw [ih (k - 1)]
      constructor
      · rintro ⟨hwk, hkPos, hle, hAll⟩
        refine ⟨by omega, fun i hi1 hi2 => ?_⟩
        by_cases hEq : i = k
        · exact hEq ▸ hwk
        · exact hAll i (by omega) (by omega)
      · rintro ⟨hle, hAll⟩
        refine ⟨hAll k (by omega) (Nat.le_refl _), by omega, by omega, fun i hi1 hi2 => hAll i (by omega) (by omega)⟩

/-- Exact trailing `a`-run length `= d` (for `1 ≤ d ≤ N`) or `≥ N + 1` (for `d = N + 1`). -/
private def runLenCap {α : Type} (a : α) (N d : Nat) : PastForm α :=
  if d ≤ N then .conj (runLenGE a d) (.neg (runLenGE a (d + 1)))
  else runLenGE a (N + 1)

/-- Exact list of all positions `i ≤ k` where `P` holds (in strictly increasing order). -/
private noncomputable def activePositions {α : Type} (w : Nat → α) (P : PastForm α) (k : Nat) : List Nat := by
  classical
  exact (List.range (k + 1)).filter (fun i => decide (pholds w P i))

private theorem activePositions_mem {α : Type} (w : Nat → α) (P : PastForm α) (k i : Nat) :
    i ∈ activePositions w P k ↔ i ≤ k ∧ pholds w P i := by
  classical
  unfold activePositions
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact and_congr (by omega) Iff.rfl

private theorem activePositions_le {α : Type} (w : Nat → α) (P : PastForm α) (k i : Nat)
    (hi : i ∈ activePositions w P k) : i ≤ k :=
  ((activePositions_mem w P k i).mp hi).1

private theorem activePositions_sorted {α : Type} (w : Nat → α) (P : PastForm α) (k : Nat) :
    ∀ r1 r2 (h1 : r1 < (activePositions w P k).length) (h2 : r2 < (activePositions w P k).length),
      r1 < r2 → (activePositions w P k)[r1] < (activePositions w P k)[r2] := by
  classical
  have hPair : (activePositions w P k).Pairwise (· < ·) := by
    unfold activePositions
    exact List.Pairwise.filter _ List.pairwise_lt_range
  intro r1 r2 h1 h2 hlt
  exact List.pairwise_iff_getElem.mp hPair r1 r2 h1 h2 hlt

/-- Extract the last element of a nonempty `activePositions` list (it equals the greatest `j ≤ k` with `P j`). -/
private theorem activePositions_last_eq {α : Type} (w : Nat → α) (P : PastForm α) (k j : Nat)
    (hjLe : j ≤ k) (hPj : pholds w P j)
    (hMax : ∀ i, j < i → i ≤ k → ¬ pholds w P i) :
    ∃ hNe : (activePositions w P k).length > 0,
      (activePositions w P k)[(activePositions w P k).length - 1]'(by omega) = j := by
  have hjMem : j ∈ activePositions w P k := (activePositions_mem w P k j).mpr ⟨hjLe, hPj⟩
  have hPos : 0 < (activePositions w P k).length := List.length_pos_of_mem hjMem
  refine ⟨hPos, ?_⟩
  let lastIdx := (activePositions w P k).length - 1
  have hLastMem : (activePositions w P k)[lastIdx]'(by omega) ∈ activePositions w P k := List.getElem_mem _
  obtain ⟨hLastLe, hLastP⟩ := (activePositions_mem w P k _).mp hLastMem
  obtain ⟨rj, hrj, hEqj⟩ := List.getElem_of_mem hjMem
  by_cases hlt : rj < lastIdx
  · have hGt : j < (activePositions w P k)[lastIdx]'(by omega) := by
      rw [← hEqj]; exact activePositions_sorted w P k rj lastIdx hrj (by omega) hlt
    exact (hMax _ hGt hLastLe hLastP).elim
  · have hEqIdx : rj = lastIdx := by omega
    simpa only [hEqIdx] using hEqj

/-- For a word over `Fin (m' + 1)` with `a = Fin.last m'`, map any non-`a` letter to `Fin m'`. -/
private def uncastB {m' : Nat} (x : Fin (m' + 1)) (hne : x ≠ Fin.last m') : Fin m' :=
  ⟨x.val, by
    have hlt := x.isLt
    have hneVal : x.val ≠ m' := fun h => hne (Fin.ext h)
    omega⟩

private theorem castSucc_uncastB {m' : Nat} (x : Fin (m' + 1)) (hne : x ≠ Fin.last m') :
    (uncastB x hne).castSucc = x :=
  Fin.ext rfl

end WilkeHelpers

/-! ### 5. Wilke's Theorem: Finite Aperiodic Semigroup → Pure-Past LTL -/

open PastForm FinSemigroup

/-- Wilke's theorem by lexicographic induction on `(S.size, m)`:
    for every finite aperiodic semigroup `S`, finite alphabet `Fin m`, map `h : Fin m → Fin S.size`,
    and target element `s : Fin S.size`, there is a pure-past formula `φ : PastForm (Fin m)`
    recognizing `evalPrefix S h w k = s`. -/
theorem wilke_semigroup :
    ∀ (sz m : Nat) (S : FinSemigroup), S.size ≤ sz →
      ∀ (h : Fin m → Fin S.size) (s : Fin S.size),
        ∃ φ : PastForm (Fin m), ∀ (w : Nat → Fin m) (k : Nat),
          pholds w φ k ↔ evalPrefix S h w k = s := by
  intro sz
  induction sz with
  | zero =>
    intro _ S hLe
    have := S.size_pos; omega
  | succ sz ihS =>
    intro m
    induction m with
    | zero =>
      intro S _ h s
      exact ⟨.bot, fun w _ => (Fin.elim0 (w 0))⟩
    | succ m' ihM =>
      intro S hSizeLe h s
      let a : Fin (m' + 1) := Fin.last m'
      let ha : Fin S.size := h a
      let B_guard : PastForm (Fin (m' + 1)) := .neg (.letter a)
      let hB : Fin m' → Fin S.size := fun b => h b.castSucc
      -- IH on strictly smaller alphabet `(S, m')`:
      have hIH_B : ∀ t : Fin S.size, ∃ ψ : PastForm (Fin m'),
          ∀ (v : Nat → Fin m') (k : Nat), pholds v ψ k ↔ evalPrefix S hB v k = t :=
        fun t => ihM S hSizeLe hB t
      -- Choose `ψB : Fin S.size → PastForm (Fin m')`
      let ψB : Fin S.size → PastForm (Fin m') := fun t => Classical.choose (hIH_B t)
      have hψB : ∀ (t : Fin S.size) (v : Nat → Fin m') (k : Nat),
          pholds v (ψB t) k ↔ evalPrefix S hB v k = t :=
        fun t => Classical.choose_spec (hIH_B t)
      -- Check whether `fun x => S.mul x ha` is surjective on `Fin S.size`
      let T_raw : List (Fin S.size) := (List.finRange S.size).map (fun x => S.mul x ha)
      let T_elems : List (Fin S.size) := dedup T_raw
      have hMemT : ∀ y : Fin S.size, y ∈ T_elems ↔ ∃ x : Fin S.size, S.mul x ha = y := by
        intro y
        simp only [T_elems, T_raw, mem_dedup, List.mem_map, List.mem_finRange, true_and]
      by_cases hSurj : ∀ y : Fin S.size, ∃ x : Fin S.size, S.mul x ha = y
      · /- ==================== CASE 1: `ha` is a RIGHT IDENTITY ==================== -/
        have hRightId : ∀ x : Fin S.size, S.mul x ha = x := right_id_of_surj_mul S ha hSurj
        let hRelB : (t : Fin S.size) → PastForm (Fin (m' + 1)) := fun t =>
          relativize B_guard (fun b => .letter b.castSucc) (ψB t)
        -- Key algebraic lemma: when `B`-positions in `0..k` are nonempty (`pos`),
        -- `evalPrefix S h w k` equals `evalPrefix S hB v (pos.length - 1)` if `w 0 ≠ a`,
        -- or `S.mul ha (evalPrefix S hB v (pos.length - 1))` if `w 0 = a`.
        have hEvalDropA : ∀ (w : Nat → Fin (m' + 1)) (k : Nat) (v : Nat → Fin m'),
            let pos := activePositions w B_guard k
            ∀ (hPosNe : 0 < pos.length)
              (hMatch : ∀ (r : Nat) (hr : r < pos.length), w pos[r] = (v r).castSucc),
              evalPrefix S h w k =
                if w 0 = a then S.mul ha (evalPrefix S hB v (pos.length - 1))
                else evalPrefix S hB v (pos.length - 1) := by
          intro w k
          induction k with
          | zero =>
            intro v pos hPosNe hMatch
            have h0 : pos[0]'hPosNe ≤ 0 := activePositions_le w B_guard 0 _ (List.getElem_mem hPosNe)
            have h0Eq : pos[0]'hPosNe = 0 := by omega
            have hw0 : w 0 = (v 0).castSucc := by
              have hm := hMatch 0 hPosNe
              simpa only [h0Eq] using hm
            have hw0Ne : w 0 ≠ a := by
              rw [hw0]; intro hEq; have := congrArg Fin.val hEq; simp [a] at this; omega
            have hLen1 : pos.length = 1 := by
              have hNoGt : pos.length > 1 → False := fun hgt => by
                have h1 := activePositions_sorted w B_guard 0 0 1 (by omega) hgt (by omega)
                have h2 := activePositions_le w B_guard 0 _ (List.getElem_mem hgt)
                dsimp only [pos] at h1 h2
                omega
              exact Classical.byContradiction (fun hne => hNoGt (by omega))
            rw [if_neg hw0Ne]
            simp only [hLen1, Nat.sub_self, evalPrefix, hB, hw0]
          | succ k ih =>
            intro v pos hPosNe hMatch
            by_cases hwk : w (k + 1) = a
            · -- `w (k + 1) = a`: absorbed on the right, and `pos` is identical to `activePositions w B_guard k`!
              have hPosEq : activePositions w B_guard (k + 1) = activePositions w B_guard k := by
                classical
                unfold activePositions
                rw [List.range_succ, List.filter_append]
                have hF : decide (pholds w B_guard (k + 1)) = false := by
                  apply decide_eq_false; simp [B_guard, pholds, hwk]
                simp [hF]
              have hPosKNe : 0 < (activePositions w B_guard k).length := by rw [← hPosEq]; exact hPosNe
              have hMatchK : ∀ (r : Nat) (hr : r < (activePositions w B_guard k).length),
                  w (activePositions w B_guard k)[r] = (v r).castSucc := by
                intro r hr
                have hr' : r < pos.length := by simpa [pos, hPosEq] using hr
                have hGet := hMatch r hr'
                simpa [pos, hPosEq] using hGet
              have hStep : evalPrefix S h w (k + 1) = evalPrefix S h w k := by
                simp only [evalPrefix, hwk]; exact hRightId _
              rw [hStep, ih v hPosKNe hMatchK]
              simp only [pos, hPosEq]
            · -- `w (k + 1) ≠ a`: `pos = activePositions w B_guard k ++ [k + 1]`!
              have hPosEq : activePositions w B_guard (k + 1) = activePositions w B_guard k ++ [k + 1] := by
                classical
                unfold activePositions
                rw [List.range_succ, List.filter_append]
                have hT : decide (pholds w B_guard (k + 1)) = true := by
                  apply decide_eq_true; simp [B_guard, pholds, hwk]
                simp [hT]
              let posK := activePositions w B_guard k
              by_cases hPosKEmpty : posK.length = 0
              · -- All of `w[0..k]` are `a`!
                have hAllA : ∀ i, i ≤ k → w i = a := by
                  intro i hi
                  exact Classical.byContradiction (fun hne => by
                    have hMem : i ∈ posK := (activePositions_mem w B_guard k i).mpr ⟨hi, hne⟩
                    have := List.length_pos_of_mem hMem; omega)
                have hPrefA : evalPrefix S h w k = ha := by
                  rw [← evalSeg_zero_eq_evalPrefix, evalSeg_const S h w a 0 k (fun i _ hi => hAllA i (by omega))]
                  have hPowId : ∀ d, sgPow S.mul ha d = ha := by
                    intro d; induction d with | zero => rfl | succ d ihd => simp [sgPow, ihd, hRightId]
                  exact hPowId k
                have hw0A : w 0 = a := hAllA 0 (Nat.zero_le _)
                have hLen1 : pos.length = 1 := by
                  simp [pos, hPosEq, posK, hPosKEmpty]
                have hGet0 : pos[0]'hPosNe = k + 1 := by
                  have hNil : posK = [] := List.eq_nil_of_length_eq_zero hPosKEmpty
                  simp [pos, hPosEq, posK, hNil]
                have hwkEq : w (k + 1) = (v 0).castSucc := hGet0 ▸ hMatch 0 hPosNe
                simp only [evalPrefix, hPrefA, hw0A, ↓reduceIte, hLen1, Nat.sub_self, hB, hwkEq]
              · have hPosKNe : 0 < posK.length := by omega
                have hLenSucc : pos.length = posK.length + 1 := by
                  simp [pos, hPosEq, posK]
                have hMatchK : ∀ (r : Nat) (hr : r < posK.length), w posK[r] = (v r).castSucc := by
                  intro r hr
                  have hr' : r < pos.length := by omega
                  have hGet := hMatch r hr'
                  have hEqPos : pos[r]'hr' = posK[r]'hr := by
                    simp [pos, hPosEq, posK, List.getElem_append_left hr]
                  exact hEqPos ▸ hGet
                have hLastPos : pos[posK.length]'(by omega) = k + 1 := by
                  simp [pos, hPosEq, posK]
                have hwkEq : w (k + 1) = (v posK.length).castSucc := hLastPos ▸ hMatch posK.length (by omega)
                have hSub : pos.length - 1 = (posK.length - 1) + 1 := by omega
                have hSubEq : (posK.length - 1) + 1 = posK.length := by omega
                rw [show evalPrefix S h w (k + 1) = S.mul (evalPrefix S h w k) (h (w (k + 1))) from rfl]
                rw [ih v hPosKNe hMatchK, hSub]
                by_cases hw0A : w 0 = a
                · simp only [hw0A, ↓reduceIte]
                  change S.mul (S.mul ha (evalPrefix S hB v (posK.length - 1))) (h (w (k + 1))) =
                    S.mul ha (S.mul (evalPrefix S hB v (posK.length - 1)) (hB (v ((posK.length - 1) + 1))))
                  rw [hSubEq, hwkEq, S.mul_assoc]
                · simp only [hw0A, ↓reduceIte]
                  change S.mul (evalPrefix S hB v (posK.length - 1)) (h (w (k + 1))) =
                    S.mul (evalPrefix S hB v (posK.length - 1)) (hB (v ((posK.length - 1) + 1)))
                  rw [hSubEq, hwkEq]
        -- Build the 3-case formula!
        let fAllA : PastForm (Fin (m' + 1)) :=
          if ha = s then alwaysPast (.letter a) else .bot
        let fStartB : PastForm (Fin (m' + 1)) :=
          .conj (startsWith B_guard) (.since (.letter a) (.conj B_guard (hRelB s)))
        let goodT := (List.finRange S.size).filter (fun t => decide (S.mul ha t = s))
        let fStartA : PastForm (Fin (m' + 1)) :=
          .conj (startsWith (.letter a))
            (orList (goodT.map (fun t => .since (.letter a) (.conj B_guard (hRelB t)))))
        refine ⟨disj fAllA (disj fStartB fStartA), fun w k => ?_⟩
        -- Helper: characterize `since (letter a) (conj B_guard (hRelB t))` at `k`!
        have hLastBIff : ∀ (t : Fin S.size),
            pholds w (.since (.letter a) (.conj B_guard (hRelB t))) k ↔
              ∃ (hPosNe : 0 < (activePositions w B_guard k).length),
                ∀ (v : Nat → Fin m'),
                  (∀ r (hr : r < (activePositions w B_guard k).length), w (activePositions w B_guard k)[r] = (v r).castSucc) →
                  evalPrefix S hB v ((activePositions w B_guard k).length - 1) = t := by
          intro t
          constructor
          · rintro ⟨j, hj, ⟨hBj, hRelj⟩, hAfter⟩
            obtain ⟨hPosNe, hLastEq⟩ := activePositions_last_eq w B_guard k j hj hBj
              (fun i hi1 hi2 hBi => hBi (hAfter i hi1 hi2))
            refine ⟨hPosNe, fun v hMatch => ?_⟩
            have hRead : ∀ r (hr : r < (activePositions w B_guard k).length) (b : Fin m'),
                pholds w (.letter b.castSucc) (activePositions w B_guard k)[r] ↔ v r = b := by
              intro r hr b
              change w (activePositions w B_guard k)[r] = b.castSucc ↔ v r = b
              rw [hMatch r hr]
              exact ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => congrArg Fin.castSucc h⟩
            have hRel := relativize_correct w B_guard (fun b => .letter b.castSucc) k (activePositions w B_guard k)
              (activePositions_sorted w B_guard k)
              (fun i hi => ⟨fun hp => (activePositions_mem w B_guard k i).mpr ⟨hi, hp⟩,
                fun hm => ((activePositions_mem w B_guard k i).mp hm).2⟩)
              (activePositions_le w B_guard k) v hRead (ψB t) ((activePositions w B_guard k).length - 1) (by omega)
            rw [hLastEq] at hRel
            exact (hψB t v ((activePositions w B_guard k).length - 1)).mp (hRel.mp (by simpa only [hRelB] using hRelj))
          · rintro ⟨hPosNe, hEval⟩
            let j := (activePositions w B_guard k)[(activePositions w B_guard k).length - 1]'(by omega)
            have hjMem : j ∈ activePositions w B_guard k := List.getElem_mem _
            obtain ⟨hjLe, hBj⟩ := (activePositions_mem w B_guard k j).mp hjMem
            have hmPos' : 0 < m' := by
              have hVal : (w j).val < m' + 1 := (w j).isLt
              have hNeVal : (w j).val ≠ m' := fun hEq => hBj (Fin.ext hEq)
              omega
            let v : Nat → Fin m' := fun r =>
              if hr : r < (activePositions w B_guard k).length then
                uncastB (w (activePositions w B_guard k)[r])
                  ((activePositions_mem w B_guard k (activePositions w B_guard k)[r]).mp (List.getElem_mem hr)).2
              else ⟨0, hmPos'⟩
            have hMatch : ∀ r (hr : r < (activePositions w B_guard k).length),
                w (activePositions w B_guard k)[r] = (v r).castSucc := by
              intro r hr
              simp only [v, hr, ↓reduceDIte]
              exact (castSucc_uncastB _ _).symm
            have hRead : ∀ r (hr : r < (activePositions w B_guard k).length) (b : Fin m'),
                pholds w (.letter b.castSucc) (activePositions w B_guard k)[r] ↔ v r = b := by
              intro r hr b
              change w (activePositions w B_guard k)[r] = b.castSucc ↔ v r = b
              rw [hMatch r hr]
              exact ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => congrArg Fin.castSucc h⟩
            have hRel := relativize_correct w B_guard (fun b => .letter b.castSucc) k (activePositions w B_guard k)
              (activePositions_sorted w B_guard k)
              (fun i hi => ⟨fun hp => (activePositions_mem w B_guard k i).mpr ⟨hi, hp⟩,
                fun hm => ((activePositions_mem w B_guard k i).mp hm).2⟩)
              (activePositions_le w B_guard k) v hRead (ψB t) ((activePositions w B_guard k).length - 1) (by omega)
            refine ⟨j, hjLe, ⟨hBj, by dsimp only [hRelB]; exact hRel.mpr ((hψB t v ((activePositions w B_guard k).length - 1)).mpr (hEval v hMatch))⟩,
              fun i hi1 hi2 => ?_⟩
            exact Classical.byContradiction (fun hBi => by
              have hiMem : i ∈ activePositions w B_guard k := (activePositions_mem w B_guard k i).mpr ⟨hi2, hBi⟩
              obtain ⟨ri, hri, hEqi⟩ := List.getElem_of_mem hiMem
              have hGt : (activePositions w B_guard k)[(activePositions w B_guard k).length - 1]'(by omega) <
                  (activePositions w B_guard k)[ri]'hri := hEqi.symm ▸ hi1
              by_cases hlt : ri < (activePositions w B_guard k).length - 1
              · have := activePositions_sorted w B_guard k ri ((activePositions w B_guard k).length - 1) hri (by omega) hlt
                omega
              · have hEq : ri = (activePositions w B_guard k).length - 1 := by omega
                subst hEq; omega)
        -- Now prove the main equivalence!
        simp only [pholds_disj, fAllA, fStartB, fStartA, pholds, pholds_startsWith, pholds_orList]
        by_cases hAllA : ∀ i, i ≤ k → w i = a
        · -- All `a`:
          have hEvalA : evalPrefix S h w k = ha := by
            rw [← evalSeg_zero_eq_evalPrefix, evalSeg_const S h w a 0 k (fun i _ hi => hAllA i (by omega))]
            have hPowId : ∀ d, sgPow S.mul ha d = ha := by
              intro d; induction d with | zero => rfl | succ d ihd => simp [sgPow, ihd, hRightId]
            exact hPowId k
          have hPosEmpty : (activePositions w B_guard k).length = 0 := by
            cases hL : activePositions w B_guard k with
            | nil => rfl
            | cons x xs =>
              have hx := (activePositions_mem w B_guard k x).mp (by simp [hL])
              exact (hx.2 (hAllA x hx.1)).elim
          rw [hEvalA]
          constructor
          · rintro (h1 | ⟨hB0, _⟩ | ⟨_, f, hf, hfk⟩)
            · by_cases hEq : ha = s
              · exact hEq
              · simp [hEq, pholds] at h1
            · exact (hB0 (hAllA 0 (Nat.zero_le _))).elim
            · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
              obtain ⟨hPosNe, _⟩ := (hLastBIff t).mp hfk
              omega
          · intro hEq
            left
            simp only [hEq, ↓reduceIte, pholds_alwaysPast, pholds]
            exact hAllA
        · -- Some `B`-letter exists in `0..k`!
          have hPosNe : 0 < (activePositions w B_guard k).length := by
            classical
            have hEx : ∃ i, i ≤ k ∧ w i ≠ a := by
              exact Classical.byContradiction (fun hno => hAllA fun i hi =>
                Classical.byContradiction (fun hne => hno ⟨i, hi, hne⟩))
            obtain ⟨i, hi, hne⟩ := hEx
            exact List.length_pos_of_mem ((activePositions_mem w B_guard k i).mpr ⟨hi, hne⟩)
          let pos := activePositions w B_guard k
          have hNonA0 : w pos[0] ≠ a := ((activePositions_mem w B_guard k pos[0]).mp (List.getElem_mem hPosNe)).2
          have hmPos : 0 < m' := by
            have h1 := (w pos[0]).isLt
            have h2 : (w pos[0]).val ≠ m' := fun h => hNonA0 (Fin.ext h)
            omega
          let v : Nat → Fin m' := fun r =>
            if hr : r < (activePositions w B_guard k).length then
              uncastB (w (activePositions w B_guard k)[r])
                ((activePositions_mem w B_guard k (activePositions w B_guard k)[r]).mp (List.getElem_mem hr)).2
            else ⟨0, hmPos⟩
          have hMatch : ∀ r (hr : r < (activePositions w B_guard k).length),
              w (activePositions w B_guard k)[r] = (v r).castSucc := by
            intro r hr; simp only [v, hr, ↓reduceDIte]; exact (castSucc_uncastB _ _).symm
          have hEval := hEvalDropA w k v hPosNe hMatch
          have hNotAllA : ¬ pholds w (if ha = s then alwaysPast (.letter a) else .bot) k := by
            split
            · rw [pholds_alwaysPast]; intro h; exact hAllA h
            · exact id
          by_cases hw0 : w 0 = a
          · simp only [hw0, ↓reduceIte] at hEval
            rw [hEval]
            constructor
            · rintro (h1 | ⟨hB0, _⟩ | ⟨_, f, hf, hfk⟩)
              · exact (hNotAllA h1).elim
              · exact (hB0 hw0).elim
              · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
                have htEq : S.mul ha t = s := of_decide_eq_true (List.mem_filter.mp ht).2
                obtain ⟨_, hEv⟩ := (hLastBIff t).mp hfk
                rw [hEv v hMatch, htEq]
            · intro hEq
              right; right
              refine ⟨hw0, .since (.letter a) (.conj B_guard (hRelB (evalPrefix S hB v ((activePositions w B_guard k).length - 1)))),
                List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hEq⟩, rfl⟩, ?_⟩
              exact (hLastBIff _).mpr ⟨hPosNe, fun v' hMatch' => by
                have hvEq : ∀ r, r ≤ (activePositions w B_guard k).length - 1 → v' r = v r := fun r hr => by
                  have hlt : r < (activePositions w B_guard k).length := by omega
                  have h1 := hMatch' r hlt
                  have h2 := hMatch r hlt
                  exact Fin.ext (by simpa using congrArg Fin.val (h1.symm.trans h2))
                exact (hψB _ v' ((activePositions w B_guard k).length - 1)).mp
                  ((pholds_prefix_eq (ψB _) ((activePositions w B_guard k).length - 1) hvEq).mpr
                    ((hψB _ v ((activePositions w B_guard k).length - 1)).mpr rfl))⟩
          · simp only [hw0, ↓reduceIte] at hEval
            rw [hEval]
            constructor
            · rintro (h1 | ⟨_, hRel⟩ | ⟨hA0, _⟩)
              · exact (hNotAllA h1).elim
              · obtain ⟨_, hEv⟩ := (hLastBIff s).mp hRel
                exact hEv v hMatch
              · exact (hw0 hA0).elim
            · intro hEq
              right; left
              refine ⟨hw0, (hLastBIff s).mpr ⟨hPosNe, fun v' hMatch' => ?_⟩⟩
              have hvEq : ∀ r, r ≤ (activePositions w B_guard k).length - 1 → v' r = v r := fun r hr => by
                have hlt : r < (activePositions w B_guard k).length := by omega
                have h1 := hMatch' r hlt
                have h2 := hMatch r hlt
                exact Fin.ext (by simpa using congrArg Fin.val (h1.symm.trans h2))
              have hEq' : evalPrefix S hB v' ((activePositions w B_guard k).length - 1) =
                  evalPrefix S hB v ((activePositions w B_guard k).length - 1) :=
                (hψB _ v' ((activePositions w B_guard k).length - 1)).mp
                  ((pholds_prefix_eq (ψB _) ((activePositions w B_guard k).length - 1) hvEq).mpr
                    ((hψB _ v ((activePositions w B_guard k).length - 1)).mpr rfl))
              exact hEq'.trans hEq
      · /- ==================== CASE 2: `T = S · ha ⊊ S` (`T.size < S.size`) ==================== -/
        obtain ⟨s0, hs0Not⟩ : ∃ s0 : Fin S.size, s0 ∉ T_elems := by
          exact Classical.byContradiction (fun hno => hSurj fun y =>
            (hMemT y).mp (Classical.byContradiction (fun hny => hno ⟨y, hny⟩)))
        have hTNd : T_elems.Nodup := nodup_dedup T_raw
        have hTNe : T_elems ≠ [] := by
          intro hNil
          have h0 : S.mul ⟨0, S.size_pos⟩ ha ∈ T_elems := (hMemT _).mpr ⟨⟨0, S.size_pos⟩, rfl⟩
          rw [hNil] at h0; cases h0
        have hTClosed : ∀ x ∈ T_elems, ∀ y ∈ T_elems, S.mul x y ∈ T_elems := by
          intro x _ y hy
          obtain ⟨z, rfl⟩ := (hMemT y).mp hy
          exact (hMemT _).mpr ⟨S.mul x z, S.mul_assoc x z ha⟩
        let T : FinSemigroup := subSemigroup S T_elems hTNd hTNe hTClosed
        have hTSizeLt : T.size < S.size := nodup_length_lt_of_missing hTNd hs0Not
        have hTSizeLe : T.size ≤ sz := by omega
        -- IH on strictly smaller semigroup `(T, T.size)` with identity map `id`:
        have hIH_T : ∀ t : Fin T.size, ∃ χ : PastForm (Fin T.size),
            ∀ (v : Nat → Fin T.size) (r : Nat), pholds v χ r ↔ evalPrefix T id v r = t :=
          fun t => ihS T.size T hTSizeLe id t
        let χT : Fin T.size → PastForm (Fin T.size) := fun t => Classical.choose (hIH_T t)
        have hχT : ∀ (t : Fin T.size) (v : Nat → Fin T.size) (r : Nat),
            pholds v (χT t) r ↔ evalPrefix T id v r = t :=
          fun t => Classical.choose_spec (hIH_T t)
        -- Aperiodicity bound `N` for `S`
        obtain ⟨N, hAp⟩ := S.aperiodic
        -- Cut point formulas:
        -- `Cut`: `B`-letter immediately preceded by `a`
        -- `Cut1`: the unique FIRST `Cut`
        -- `Cut2`: every NON-FIRST `Cut`
        let Cut : PastForm (Fin (m' + 1)) := .conj B_guard (.prev (.letter a))
        let Cut1 : PastForm (Fin (m' + 1)) := .conj Cut (.neg (.prev (eventuallyPast Cut)))
        let Cut2 : PastForm (Fin (m' + 1)) := .conj Cut (.prev (eventuallyPast Cut))
        -- Formula `fBlockB u`: at a `B`-position `q`, the contiguous `B`-run ending at `q` evaluates to `u`
        let fBlockB (u : Fin S.size) : PastForm (Fin (m' + 1)) :=
          .conj B_guard (inBlock B_guard (ψB u))
        -- Formula `fBA t`: at an `a`-position `k` preceded by some `B`-letter, the maximal `B^+ a^+` suffix
        -- ending at `k` evaluates to `t` (in `S`)!
        let fBA (t : Fin S.size) : PastForm (Fin (m' + 1)) :=
          orList ((List.finRange S.size).flatMap fun u =>
            (List.range (N + 1)).filterMap fun d0 =>
              let d := d0 + 1
              if S.mul u (sgPow S.mul ha d0) = t then
                some (.conj (runLenCap a N d) (.since (.letter a) (fBlockB u)))
              else none)
        -- Formula `fOnlyA t`: at `k`, `w[0..k]` is all `a`'s and evaluates to `t`
        let fOnlyA (t : Fin S.size) : PastForm (Fin (m' + 1)) :=
          .conj (alwaysPast (.letter a))
            (orList ((List.range (N + 1)).filterMap fun d0 =>
              let d := d0 + 1
              if sgPow S.mul ha d0 = t then some (runLenCap a N d) else none))
        -- Formula `fSegOpt t`: holds at `k` (assuming `k` is in a `B^+ a^*` segment starting at `first`
        -- with `first = 0 ∨ w (first - 1) = a` and no `Cut` in `(first, k]`) iff `evalSeg S h w first (k - first) = t`!
        let fSegOpt (t : Fin S.size) : PastForm (Fin (m' + 1)) :=
          disj (fBlockB t) (fBA t)
        -- Formula `fNoCut t`: when there is NO `Cut` in `0..k`, holds iff `evalPrefix S h w k = t`!
        let fNoCut (t : Fin S.size) : PastForm (Fin (m' + 1)) :=
          disj (fOnlyA t) (fSegOpt t)
        -- Key helper 1: `fBlockB u` at a contiguous `B`-segment `[first .. q]`!
        have hfBlockB_iff : ∀ (w : Nat → Fin (m' + 1)) (first q : Nat) (hLe : first ≤ q)
            (hOnB : ∀ i, first ≤ i → i ≤ q → w i ≠ a)
            (hBdry : 0 < first → w (first - 1) = a)
            (u : Fin S.size),
            pholds w (fBlockB u) q ↔ evalSeg S h w first (q - first) = u := by
          intro w first q hLe hOnB hBdry u
          have hmPos : 0 < m' := by
            have h1 := (w q).isLt
            have h2 : (w q).val ≠ m' := fun hEq => hOnB q hLe (Nat.le_refl _) (Fin.ext hEq)
            omega
          let v : Nat → Fin m' := fun t =>
            if ht : first + t ≤ q then uncastB (w (first + t)) (hOnB (first + t) (by omega) ht)
            else ⟨0, hmPos⟩
          have hMatch : ∀ t, first + t ≤ q → w (first + t) = (v t).castSucc := by
            intro t ht; simp only [v, ht, ↓reduceDIte, castSucc_uncastB]
          have hEvalEq : evalSeg S h w first (q - first) = evalPrefix S hB v (q - first) := by
            rw [evalSeg_shift]
            have hAux : ∀ d, first + d ≤ q →
                evalPrefix S h (fun t => w (first + t)) d = evalPrefix S hB v d := by
              intro d hd
              induction d with
              | zero =>
                change h (w (first + 0)) = hB (v 0)
                rw [hMatch 0 hd]
              | succ d ihd =>
                change S.mul (evalPrefix S h (fun t => w (first + t)) d) (h (w (first + (d + 1)))) =
                  S.mul (evalPrefix S hB v d) (hB (v (d + 1)))
                rw [ihd (by omega), hMatch (d + 1) hd]
            exact hAux (q - first) (by omega)
          have hIn := inBlock_correct w B_guard first q hLe
            (fun i hi1 hi2 => hOnB i hi1 hi2)
            (fun hPos hB => hB (hBdry hPos))
            v hMatch (ψB u) (q - first) (by omega)
          rw [show first + (q - first) = q by omega] at hIn
          simp only [fBlockB, pholds, B_guard]
          rw [hIn, hψB, hEvalEq]
          exact ⟨fun h => h.2, fun h => ⟨hOnB q hLe (Nat.le_refl _), h⟩⟩
        -- Key helper 2: `runLenCap a N d` when `w[q+1..k]` is all `a` and `w q ≠ a`!
        have hRunCap_iff : ∀ (w : Nat → Fin (m' + 1)) (q k : Nat) (hqk : q < k)
            (hqB : w q ≠ a) (hAllA : ∀ i, q < i → i ≤ k → w i = a)
            (d0 : Nat) (hd0 : d0 < N + 1),
            pholds w (runLenCap a N (d0 + 1)) k ↔
              (if d0 + 1 ≤ N then k - q = d0 + 1 else N + 1 ≤ k - q) := by
          intro w q k hqk hqB hAllA d0 hd0
          have hGE : ∀ d, pholds w (runLenGE a d) k ↔ d ≤ k - q := by
            intro d
            rw [pholds_runLenGE]
            constructor
            · rintro ⟨hle, hAll⟩
              exact Classical.byContradiction (fun hgt => hqB (hAll q (by omega) (by omega)))
            · intro hle
              exact ⟨by omega, fun i hi1 hi2 => hAllA i (by omega) hi2⟩
          unfold runLenCap
          split
          · rename_i hle
            simp only [pholds, hGE]; omega
          · rename_i hgt
            have hEq : d0 = N := by omega
            simp only [hGE]
        -- Key helper 3: `fSegOpt t` on any `B^+ a^*` segment `[first .. k]` (where `w first ≠ a`,
        -- `first = 0 ∨ w (first - 1) = a`, and NO `Cut` in `(first, k]`)!
        have hfSegOpt_iff : ∀ (w : Nat → Fin (m' + 1)) (first k : Nat) (hLe : first ≤ k)
            (hFirstB : w first ≠ a)
            (hBdry : 0 < first → w (first - 1) = a)
            (hNoCutIn : ∀ i, first < i → i ≤ k → ¬ pholds w Cut i)
            (t : Fin S.size),
            pholds w (fSegOpt t) k ↔ evalSeg S h w first (k - first) = t := by
          intro w first k hLe hFirstB hBdry hNoCutIn t
          -- First: `w[first..k]` splits into `B^+` (`[first..q]`) followed by `a^*` (`(q..k]`)!
          have hNoA_before_B : ∀ i j, first ≤ i → i < j → j ≤ k → w j ≠ a → w i ≠ a := by
            intro i j hi hij hjk hjB hiA
            -- Find the LEAST r in (i, j] with w r ≠ a!
            have hEx : ∃ r, i < r ∧ r ≤ j ∧ w r ≠ a := ⟨j, hij, Nat.le_refl _, hjB⟩
            have hMin : ∀ m, (∃ r, i < r ∧ r ≤ m ∧ w r ≠ a) →
                ∃ r, i < r ∧ r ≤ m ∧ w r ≠ a ∧ ∀ u, i < u → u < r → w u = a := by
              intro m
              induction m with
              | zero => rintro ⟨r, h1, h2, _⟩; omega
              | succ m ihm =>
                intro hE
                by_cases hPrev : ∃ r, i < r ∧ r ≤ m ∧ w r ≠ a
                · obtain ⟨r, h1, h2, h3, h4⟩ := ihm hPrev
                  exact ⟨r, h1, by omega, h3, h4⟩
                · obtain ⟨r, h1, h2, h3⟩ := hE
                  have hEq : r = m + 1 := by
                    by_cases hlt : r ≤ m
                    · exact (hPrev ⟨r, h1, hlt, h3⟩).elim
                    · omega
                  subst hEq
                  exact ⟨m + 1, h1, Nat.le_refl _, h3, fun u hu1 hu2 =>
                    Classical.byContradiction (fun hne => hPrev ⟨u, hu1, by omega, hne⟩)⟩
            obtain ⟨r, hir, hrj, hrB, hPrevA⟩ := hMin j hEx
            apply hNoCutIn r (by omega) (by omega)
            refine ⟨hrB, by omega, ?_⟩
            by_cases hEq : r - 1 = i
            · exact hEq ▸ hiA
            · exact hPrevA (r - 1) (by omega) (by omega)
          by_cases hwk : w k = a
          · -- Ends with `a`: `fBlockB t` is false; `fBA t` holds iff `evalSeg = t`!
            -- Find the LAST `q ∈ [first, k)` with `w q ≠ a`!
            have hMaxB : ∀ m, first ≤ m → (∃ q, first ≤ q ∧ q ≤ m ∧ w q ≠ a) →
                ∃ q, first ≤ q ∧ q ≤ m ∧ w q ≠ a ∧ ∀ i, q < i → i ≤ m → w i = a := by
              intro m
              induction m with
              | zero =>
                intro hfm ⟨q, h1, h2, h3⟩
                exact ⟨q, h1, h2, h3, fun i hi1 hi2 => by omega⟩
              | succ m ihm =>
                intro hfm hE
                by_cases hTop : w (m + 1) ≠ a
                · exact ⟨m + 1, hfm, Nat.le_refl _, hTop, fun i hi1 hi2 => by omega⟩
                · have hPrev : ∃ q, first ≤ q ∧ q ≤ m ∧ w q ≠ a := by
                    obtain ⟨q, h1, h2, h3⟩ := hE
                    by_cases hEq : q = m + 1
                    · exact (hTop (hEq ▸ h3)).elim
                    · exact ⟨q, h1, by omega, h3⟩
                  obtain ⟨q, h1, h2, h3, h4⟩ := ihm (by obtain ⟨q', h1', h2', _⟩ := hPrev; omega) hPrev
                  refine ⟨q, h1, by omega, h3, fun i hi1 hi2 => ?_⟩
                  by_cases hEq : i = m + 1
                  · exact Classical.byContradiction (fun hne => hTop (hEq ▸ hne))
                  · exact h4 i hi1 (by omega)
            obtain ⟨q, hfq, hqkLe, hqB, hAfterA⟩ := hMaxB k hLe ⟨first, Nat.le_refl _, hLe, hFirstB⟩
            have hqk : q < k := by
              by_cases hEq : q = k
              · exact (hqB (hEq ▸ hwk)).elim
              · omega
            have hOnB : ∀ i, first ≤ i → i ≤ q → w i ≠ a := fun i hi1 hi2 =>
              if hEq : i = q then hEq ▸ hqB else hNoA_before_B i q hi1 (by omega) (by omega) hqB
            -- Split `evalSeg S h w first (k - first)` at `q`!
            have hSplitEval : evalSeg S h w first (k - first) =
                S.mul (evalSeg S h w first (q - first)) (sgPow S.mul ha (k - q - 1)) := by
              have hEqD : k - first = (q - first) + (k - q - 1) + 1 := by omega
              rw [hEqD, evalSeg_split]
              congr 1
              have hEq1 : first + (q - first) + 1 = q + 1 := by omega
              rw [hEq1]
              exact evalSeg_const S h w a (q + 1) (k - q - 1) (fun i hi1 hi2 => hAfterA i (by omega) (by omega))
            -- Characterize `since (letter a) (fBlockB u)` at `k`:
            have hSinceBlock : ∀ u : Fin S.size,
                pholds w (.since (.letter a) (fBlockB u)) k ↔ evalSeg S h w first (q - first) = u := by
              intro u
              constructor
              · rintro ⟨j, hj, hBj, hMid⟩
                have hjEq : j = q := by
                  by_cases hgt : q < j
                  · exact (hBj.1 (hAfterA j hgt hj)).elim
                  · by_cases hlt : j < q
                    · exact (hqB (hMid q hlt (Nat.le_of_lt hqk))).elim
                    · omega
                subst hjEq
                exact (hfBlockB_iff w first j hfq hOnB hBdry u).mp hBj
              · intro hEq
                exact ⟨q, Nat.le_of_lt hqk, (hfBlockB_iff w first q hfq hOnB hBdry u).mpr hEq,
                  fun i hi1 hi2 => hAfterA i hi1 hi2⟩
            simp only [fSegOpt, pholds_disj, fBlockB, pholds, B_guard, hwk, not_true_eq_false, false_and, false_or]
            simp only [fBA, pholds_orList]
            rw [hSplitEval]
            constructor
            · rintro ⟨f, hf, hfk⟩
              obtain ⟨u, _, hf'⟩ := List.mem_flatMap.mp hf
              obtain ⟨d0, hd0Mem, hfEq⟩ := List.mem_filterMap.mp hf'
              have hd0 : d0 < N + 1 := List.mem_range.mp hd0Mem
              split at hfEq
              · rename_i hMulEq
                injection hfEq with hEqF; subst hEqF
                obtain ⟨hCap, hBlk⟩ := hfk
                have hU := (hSinceBlock u).mp hBlk
                have hC := (hRunCap_iff w q k hqk hqB hAfterA d0 hd0).mp hCap
                rw [hU]
                by_cases hle : d0 + 1 ≤ N
                · simp only [hle, ↓reduceIte] at hC
                  rw [show k - q - 1 = d0 by omega, hMulEq]
                · simp only [hle, ↓reduceIte] at hC
                  have hd0Eq : d0 = N := by omega
                  rw [sgPow_ge_eq S hAp ha (k - q - 1) (by omega), ← hd0Eq, hMulEq]
              · cases hfEq
            · intro hEq
              let u := evalSeg S h w first (q - first)
              let d0 := min (k - q - 1) N
              have hd0Lt : d0 < N + 1 := by omega
              have hPowEq : sgPow S.mul ha d0 = sgPow S.mul ha (k - q - 1) := by
                by_cases hle : k - q - 1 ≤ N
                · simp [d0, Nat.min_eq_left hle]
                · simp only [d0, Nat.min_eq_right (show N ≤ k - q - 1 by omega)]
                  exact (sgPow_ge_eq S hAp ha (k - q - 1) (by omega)).symm
              have hMulEq : S.mul u (sgPow S.mul ha d0) = t := by rw [hPowEq]; exact hEq
              refine ⟨.conj (runLenCap a N (d0 + 1)) (.since (.letter a) (fBlockB u)), ?_, ?_⟩
              · apply List.mem_flatMap.mpr
                refine ⟨u, List.mem_finRange u, List.mem_filterMap.mpr ⟨d0, List.mem_range.mpr hd0Lt, ?_⟩⟩
                simp [hMulEq]
              · refine ⟨(hRunCap_iff w q k hqk hqB hAfterA d0 hd0Lt).mpr ?_, (hSinceBlock u).mpr rfl⟩
                by_cases hle : d0 + 1 ≤ N
                · simp only [hle, ↓reduceIte]; omega
                · simp only [hle, ↓reduceIte]; omega
          · -- Ends with `B`: all of `[first..k]` is in `B`! `fBA t` is false; `fBlockB t` holds iff `evalSeg = t`!
            have hOnB : ∀ i, first ≤ i → i ≤ k → w i ≠ a := fun i hi1 hi2 =>
              if hEq : i = k then hEq ▸ hwk else hNoA_before_B i k hi1 (by omega) (Nat.le_refl _) hwk
            have hNotBA : ¬ pholds w (fBA t) k := by
              rw [pholds_orList]
              rintro ⟨f, hf, hfk⟩
              obtain ⟨u, _, hf'⟩ := List.mem_flatMap.mp hf
              obtain ⟨d0, hd0Mem, hfEq⟩ := List.mem_filterMap.mp hf'
              split at hfEq
              · injection hfEq with hEqF; subst hEqF
                have hCap := hfk.1
                unfold runLenCap at hCap
                split at hCap
                · have hGE := (pholds_runLenGE w a (d0 + 1) k).mp hCap.1
                  exact hwk (hGE.2 k (by omega) (Nat.le_refl _))
                · have hGE := (pholds_runLenGE w a (N + 1) k).mp hCap
                  exact hwk (hGE.2 k (by omega) (Nat.le_refl _))
              · cases hfEq
            simp only [fSegOpt, pholds_disj, hNotBA, or_false]
            exact hfBlockB_iff w first k hLe hOnB hBdry t
        -- Key helper 4: `fNoCut t` when there is NO `Cut` in `0..k`!
        have hfNoCut_iff : ∀ (w : Nat → Fin (m' + 1)) (k : Nat)
            (hNoCut : ∀ i, i ≤ k → ¬ pholds w Cut i) (t : Fin S.size),
            pholds w (fNoCut t) k ↔ evalPrefix S h w k = t := by
          intro w k hNoCut t
          by_cases hw0 : w 0 = a
          · -- Since `w 0 = a` and no `Cut` in `0..k`, ALL of `w[0..k]` is `a`!
            have hAllA : ∀ i, i ≤ k → w i = a := by
              intro i hi
              induction i with
              | zero => exact hw0
              | succ i ihi =>
                have hiA := ihi (by omega)
                exact Classical.byContradiction (fun hne => hNoCut (i + 1) hi ⟨hne, by omega, hiA⟩)
            have hEvalA : evalPrefix S h w k = sgPow S.mul ha k := by
              rw [← evalSeg_zero_eq_evalPrefix]
              exact evalSeg_const S h w a 0 k (fun i _ hi => hAllA i (by omega))
            have hNotSeg : ¬ pholds w (fSegOpt t) k := by
              rw [pholds_disj]
              rintro (hBlk | hBA)
              · exact hBlk.1 (hAllA k (Nat.le_refl _))
              · rw [pholds_orList] at hBA
                obtain ⟨f, hf, hfk⟩ := hBA
                obtain ⟨u, _, hf'⟩ := List.mem_flatMap.mp hf
                obtain ⟨d0, _, hfEq⟩ := List.mem_filterMap.mp hf'
                split at hfEq
                · injection hfEq with hEqF; subst hEqF
                  obtain ⟨j, hj, hBj, _⟩ := hfk.2
                  exact hBj.1 (hAllA j hj)
                · cases hfEq
            simp only [fNoCut, pholds_disj, hNotSeg, or_false, fOnlyA, pholds, pholds_alwaysPast, pholds_orList]
            rw [hEvalA]
            have hGE : ∀ d, pholds w (runLenGE a d) k ↔ d ≤ k + 1 := by
              intro d
              rw [pholds_runLenGE]
              exact ⟨fun h => h.1, fun h => ⟨h, fun i _ hi => hAllA i hi⟩⟩
            constructor
            · rintro ⟨_, f, hf, hfk⟩
              obtain ⟨d0, hd0Mem, hfEq⟩ := List.mem_filterMap.mp hf
              have hd0 : d0 < N + 1 := List.mem_range.mp hd0Mem
              split at hfEq
              · rename_i hPowEq
                injection hfEq with hEqF; subst hEqF
                unfold runLenCap at hfk
                split at hfk
                · simp only [pholds, hGE] at hfk
                  have hkEq : k = d0 := by omega
                  rw [hkEq, hPowEq]
                · simp only [hGE] at hfk
                  have hd0Eq : d0 = N := by omega
                  rw [sgPow_ge_eq S hAp ha k (by omega), ← hd0Eq, hPowEq]
              · cases hfEq
            · intro hEq
              let d0 := min k N
              have hd0Lt : d0 < N + 1 := by omega
              have hPowEq : sgPow S.mul ha d0 = t := by
                by_cases hle : k ≤ N
                · simp only [d0, Nat.min_eq_left hle]; exact hEq
                · simp only [d0, Nat.min_eq_right (show N ≤ k by omega)]
                  rw [← sgPow_ge_eq S hAp ha k (by omega)]; exact hEq
              refine ⟨hAllA, runLenCap a N (d0 + 1), List.mem_filterMap.mpr ⟨d0, List.mem_range.mpr hd0Lt, ?_⟩, ?_⟩
              · simp [hPowEq]
              · unfold runLenCap
                split
                · simp only [pholds, hGE]; omega
                · simp only [hGE]; omega
          · -- `w 0 ≠ a`: `fOnlyA t` is false, and `fSegOpt t` characterizes `evalSeg 0 k = evalPrefix k`!
            have hNotOnlyA : ¬ pholds w (fOnlyA t) k := fun h =>
              hw0 ((pholds_alwaysPast w (.letter a) k).mp h.1 0 (Nat.zero_le _))
            simp only [fNoCut, pholds_disj, hNotOnlyA, false_or]
            have := hfSegOpt_iff w 0 k (Nat.zero_le _) hw0 (fun hPos => by omega)
              (fun i _ hi => hNoCut i hi) t
            simpa [evalSeg_zero_eq_evalPrefix] using this
        -- Helper to index `T_elems` by `Fin T.size` cleanly
        let T_at (t' : Fin T.size) : Fin S.size := T_elems[t'.val]'t'.isLt
        -- Now build the 3 pieces of the final Case 2 formula!
        let fCase0 : PastForm (Fin (m' + 1)) :=
          .conj (.neg (eventuallyPast Cut)) (fNoCut s)
        let fCase1 : PastForm (Fin (m' + 1)) :=
          .conj (eventuallyPast Cut) (.conj (.neg (eventuallyPast Cut2))
            (orList ((List.finRange S.size).flatMap fun s1 =>
              (List.finRange S.size).filterMap fun s2 =>
                if S.mul s1 s2 = s then
                  some (.conj (eventuallyPast (.conj Cut1 (.prev (fNoCut s1)))) (fSegOpt s2))
                else none)))
        let relMid (t : Fin T.size) : PastForm (Fin (m' + 1)) :=
          .since (.neg Cut2) (.conj Cut2 (relativize Cut2 (fun t' : Fin T.size => .prev (fBA (T_at t'))) (χT t)))
        let fCase2 : PastForm (Fin (m' + 1)) :=
          .conj (eventuallyPast Cut2)
            (orList ((List.finRange S.size).flatMap fun s1 =>
              (List.finRange T.size).flatMap fun tMid =>
                (List.finRange S.size).filterMap fun sLast =>
                  if S.mul (S.mul s1 (T_at tMid)) sLast = s then
                    some (.conj (eventuallyPast (.conj Cut1 (.prev (fNoCut s1))))
                                (.conj (relMid tMid) (fSegOpt sLast)))
                  else none))
        refine ⟨disj fCase0 (disj fCase1 fCase2), fun w k => ?_⟩
        -- Analyze the list `cuts := activePositions w Cut k`!
        let cuts := activePositions w Cut k
        have hCSorted : ∀ r1 r2 (h1 : r1 < cuts.length) (h2 : r2 < cuts.length),
            r1 < r2 → cuts[r1] < cuts[r2] := activePositions_sorted w Cut k
        have hCMem : ∀ i, i ∈ cuts ↔ i ≤ k ∧ pholds w Cut i := activePositions_mem w Cut k
        have hCLe : ∀ i ∈ cuts, i ≤ k := activePositions_le w Cut k
        -- Helper: `Cut1` holds at `i ≤ k` iff `i = cuts[0]`!
        have hCut1_iff : ∀ (hNe : 0 < cuts.length) (i : Nat), i ≤ k →
            (pholds w Cut1 i ↔ i = cuts[0]'hNe) := by
          intro hNe i hi
          constructor
          · rintro ⟨hCuti, hNoPrev⟩
            obtain ⟨r, hr, hEqr⟩ := List.getElem_of_mem ((hCMem i).mpr ⟨hi, hCuti⟩)
            by_cases hr0 : r = 0
            · subst hr0; exact hEqr.symm
            · exfalso
              have hLt : cuts[0]'hNe < i := hEqr ▸ hCSorted 0 r hNe hr (by omega)
              have hCut0 : pholds w Cut (cuts[0]'hNe) := ((hCMem _).mp (List.getElem_mem hNe)).2
              exact hNoPrev ⟨by omega, (pholds_eventuallyPast ..).mpr ⟨cuts[0]'hNe, by omega, hCut0⟩⟩
          · rintro rfl
            have hCut0 : pholds w Cut (cuts[0]'hNe) := ((hCMem _).mp (List.getElem_mem hNe)).2
            refine ⟨hCut0, fun ⟨hPos, hEv⟩ => ?_⟩
            obtain ⟨j, hj, hCutj⟩ := (pholds_eventuallyPast ..).mp hEv
            have hjLe : j ≤ k := Nat.le_trans (by omega) (hCLe _ (List.getElem_mem hNe))
            obtain ⟨r, hr, hEqr⟩ := List.getElem_of_mem ((hCMem j).mpr ⟨hjLe, hCutj⟩)
            by_cases hr0 : r = 0
            · subst hr0; omega
            · have := hCSorted 0 r hNe hr (by omega); omega
        -- Helper: `Cut2` holds at `i ≤ k` iff `i = cuts[r]` for some `1 ≤ r < cuts.length`!
        have hCut2_iff : ∀ (i : Nat), i ≤ k →
            (pholds w Cut2 i ↔ ∃ (r : Nat) (hr : r < cuts.length), 0 < r ∧ i = cuts[r]'hr) := by
          intro i hi
          constructor
          · rintro ⟨hCuti, hPos, hEv⟩
            obtain ⟨r, hr, hEqr⟩ := List.getElem_of_mem ((hCMem i).mpr ⟨hi, hCuti⟩)
            obtain ⟨j, hj, hCutj⟩ := (pholds_eventuallyPast ..).mp hEv
            have hjLe : j ≤ k := Nat.le_trans (by omega) hi
            obtain ⟨r0, hr0, hEqr0⟩ := List.getElem_of_mem ((hCMem j).mpr ⟨hjLe, hCutj⟩)
            have hrPos : 0 < r := by
              by_cases h0 : r = 0
              · subst h0
                by_cases hr00 : r0 = 0
                · subst hr00; omega
                · have := hCSorted 0 r0 hr hr0 (by omega); omega
              · omega
            exact ⟨r, hr, hrPos, hEqr.symm⟩
          · rintro ⟨r, hr, hrPos, rfl⟩
            have h0Lt : 0 < cuts.length := by omega
            have hCutr : pholds w Cut (cuts[r]'hr) := ((hCMem _).mp (List.getElem_mem hr)).2
            have hCut0 : pholds w Cut (cuts[0]'h0Lt) := ((hCMem _).mp (List.getElem_mem h0Lt)).2
            have hLt : cuts[0]'h0Lt < cuts[r]'hr := hCSorted 0 r h0Lt hr hrPos
            exact ⟨hCutr, by omega, (pholds_eventuallyPast ..).mpr ⟨cuts[0]'h0Lt, by omega, hCut0⟩⟩
        -- Helper: `eventuallyPast Cut1 ∧ prev (fNoCut s1)` iff `evalPrefix (cuts[0] - 1) = s1`!
        have hFirstPiece : ∀ (hNe : 0 < cuts.length) (s1 : Fin S.size),
            pholds w (eventuallyPast (.conj Cut1 (.prev (fNoCut s1)))) k ↔
              evalPrefix S h w (cuts[0]'hNe - 1) = s1 := by
          intro hNe s1
          have hCut0 := ((hCMem _).mp (List.getElem_mem hNe)).2
          have h0Le := hCLe _ (List.getElem_mem hNe)
          have h0Pos : 0 < cuts[0]'hNe := hCut0.2.1
          have hNoCutBefore : ∀ i, i ≤ cuts[0]'hNe - 1 → ¬ pholds w Cut i := by
            intro i hi hCuti
            obtain ⟨r, hr, hEqr⟩ := List.getElem_of_mem ((hCMem i).mpr ⟨by omega, hCuti⟩)
            by_cases hr0 : r = 0
            · subst hr0; omega
            · have := hCSorted 0 r hNe hr (by omega); omega
          rw [pholds_eventuallyPast]
          constructor
          · rintro ⟨j, hj, hC1j, _, hNoC⟩
            have hjEq : j = cuts[0]'hNe := (hCut1_iff hNe j hj).mp hC1j
            subst hjEq
            exact (hfNoCut_iff w _ hNoCutBefore s1).mp hNoC
          · intro hEq
            exact ⟨cuts[0]'hNe, h0Le, (hCut1_iff hNe _ h0Le).mpr rfl, h0Pos,
              (hfNoCut_iff w _ hNoCutBefore s1).mpr hEq⟩
        -- Helper: `fSegOpt sLast` at `k` when `cuts` is nonempty iff `evalSeg (cuts.last) (k - cuts.last) = sLast`!
        have hLastPiece : ∀ (hNe : 0 < cuts.length) (sLast : Fin S.size),
            let pLast := cuts[cuts.length - 1]'(by omega)
            pholds w (fSegOpt sLast) k ↔ evalSeg S h w pLast (k - pLast) = sLast := by
          intro hNe sLast pLast
          have hMemLast : pLast ∈ cuts := List.getElem_mem (show cuts.length - 1 < cuts.length by omega)
          obtain ⟨hLastLe, hCutLast⟩ := (hCMem pLast).mp hMemLast
          have hNoCutAfter : ∀ i, pLast < i → i ≤ k → ¬ pholds w Cut i := by
            intro i hi1 hi2 hCuti
            obtain ⟨r, hr, hEqr⟩ := List.getElem_of_mem ((hCMem i).mpr ⟨hi2, hCuti⟩)
            by_cases hlt : r < cuts.length - 1
            · have := hCSorted r (cuts.length - 1) hr (by omega) hlt; omega
            · have hEq : r = cuts.length - 1 := by omega
              subst hEq; omega
          exact hfSegOpt_iff w pLast k hLastLe hCutLast.1 (fun _ => hCutLast.2.2) hNoCutAfter sLast
        -- Now split on `cuts.length = 0`, `cuts.length = 1`, `cuts.length ≥ 2`!
        simp only [pholds_disj]
        by_cases hLen0 : cuts.length = 0
        · -- `r = 0`: no `Cut` in `0..k`!
          have hNoCut : ∀ i, i ≤ k → ¬ pholds w Cut i := fun i hi hC => by
            have := List.length_pos_of_mem ((hCMem i).mpr ⟨hi, hC⟩); omega
          have hNotEvCut : ¬ pholds w (eventuallyPast Cut) k := by
            rw [pholds_eventuallyPast]; rintro ⟨i, hi, hC⟩; exact hNoCut i hi hC
          have hNotEvCut2 : ¬ pholds w (eventuallyPast Cut2) k := by
            rw [pholds_eventuallyPast]; rintro ⟨i, hi, hC, _⟩; exact hNoCut i hi hC
          simp only [fCase0, fCase1, fCase2, pholds, hNotEvCut, hNotEvCut2, not_false_eq_true, true_and,
            false_and, or_false]
          exact hfNoCut_iff w k hNoCut s
        · have hPosCuts : 0 < cuts.length := by omega
          have hEvCut : pholds w (eventuallyPast Cut) k := by
            rw [pholds_eventuallyPast]
            have hM := (hCMem _).mp (List.getElem_mem hPosCuts)
            exact ⟨cuts[0]'hPosCuts, hM.1, hM.2⟩
          by_cases hLen1 : cuts.length = 1
          · -- `r = 1`: unique `Cut` at `p1 = cuts[0]`!
            have hNotEvCut2 : ¬ pholds w (eventuallyPast Cut2) k := by
              rw [pholds_eventuallyPast]
              rintro ⟨i, hi, hC2⟩
              obtain ⟨r, hr, hrPos, _⟩ := (hCut2_iff i hi).mp hC2
              omega
            let p1 := cuts[0]'hPosCuts
            have hp1Le := hCLe p1 (List.getElem_mem hPosCuts)
            have hp1Pos : 0 < p1 := ((hCMem p1).mp (List.getElem_mem hPosCuts)).2.2.1
            have hSplit1 : evalPrefix S h w k =
                S.mul (evalPrefix S h w (p1 - 1)) (evalSeg S h w p1 (k - p1)) := by
              rw [← evalSeg_zero_eq_evalPrefix, ← evalSeg_zero_eq_evalPrefix]
              have hEqK : k = (p1 - 1) + (k - p1) + 1 := by omega
              conv => lhs; rw [hEqK]
              rw [evalSeg_split]
              congr 1; congr 1; omega
            have hLastEq1 : cuts[cuts.length - 1]'(by omega) = p1 := by
              have h0 : cuts.length - 1 = 0 := by omega
              simp [p1, h0]
            simp only [fCase0, fCase1, fCase2, pholds, hEvCut, hNotEvCut2, not_true_eq_false, not_false_eq_true,
              false_and, true_and, false_or, or_false, pholds_orList]
            rw [hSplit1]
            constructor
            · rintro ⟨f, hf, hfk⟩
              obtain ⟨s1, _, hf'⟩ := List.mem_flatMap.mp hf
              obtain ⟨s2, _, hfEq⟩ := List.mem_filterMap.mp hf'
              split at hfEq
              · rename_i hMulEq
                injection hfEq with hEqF; subst hEqF
                have h1 := (hFirstPiece hPosCuts s1).mp hfk.1
                have h2 := (hLastPiece hPosCuts s2).mp hfk.2
                rw [hLastEq1] at h2
                rw [h1, h2, hMulEq]
              · cases hfEq
            · intro hEq
              let s1 := evalPrefix S h w (p1 - 1)
              let s2 := evalSeg S h w p1 (k - p1)
              refine ⟨.conj (eventuallyPast (.conj Cut1 (.prev (fNoCut s1)))) (fSegOpt s2), ?_, ?_⟩
              · apply List.mem_flatMap.mpr
                refine ⟨s1, List.mem_finRange s1, List.mem_filterMap.mpr ⟨s2, List.mem_finRange s2, ?_⟩⟩
                simp [s1, s2, hEq]
              · exact ⟨(hFirstPiece hPosCuts s1).mpr rfl,
                  (hLastPiece hPosCuts s2).mpr (by rw [hLastEq1])⟩
          · -- `r ≥ 2`: at least two `Cut` positions (`cuts.length ≥ 2`)!
            have hLenGe2 : 2 ≤ cuts.length := by omega
            have hEvCut2 : pholds w (eventuallyPast Cut2) k := by
              rw [pholds_eventuallyPast]
              have hM := hCLe _ (List.getElem_mem (show 1 < cuts.length by omega))
              exact ⟨cuts[1]'(by omega), hM, (hCut2_iff _ hM).mpr ⟨1, by omega, by omega, rfl⟩⟩
            let cuts2 := activePositions w Cut2 k
            have hC2Sorted : ∀ r1 r2 (h1 : r1 < cuts2.length) (h2 : r2 < cuts2.length),
                r1 < r2 → cuts2[r1] < cuts2[r2] := activePositions_sorted w Cut2 k
            have hC2Mem : ∀ i, i ∈ cuts2 ↔ i ≤ k ∧ pholds w Cut2 i := activePositions_mem w Cut2 k
            have hC2Le : ∀ i ∈ cuts2, i ≤ k := activePositions_le w Cut2 k
            -- Characterize `cuts2` explicitly: `cuts2 = cuts.tail`!
            have hCuts2Eq : cuts2 = cuts.tail := by
              have hTailMem : ∀ i, i ∈ cuts.tail ↔ ∃ (r : Nat) (hr : r < cuts.length), 0 < r ∧ i = cuts[r]'hr := by
                intro i
                constructor
                · intro hi
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
                  have hj' : j + 1 < cuts.length := by rw [List.length_tail] at hj; omega
                  exact ⟨j + 1, hj', by omega, by simp [List.getElem_tail]⟩
                · rintro ⟨r, hr, hrPos, rfl⟩
                  have hj : r - 1 < cuts.tail.length := by rw [List.length_tail]; omega
                  have hEq : cuts.tail[r - 1]'hj = cuts[r]'hr := by
                    rw [List.getElem_tail]; congr 1; omega
                  rw [← hEq]; exact List.getElem_mem hj
              have hSameMem : ∀ i, i ∈ cuts2 ↔ i ∈ cuts.tail := fun i => by
                rw [hC2Mem, hTailMem]
                constructor
                · rintro ⟨hiLe, hC2i⟩; exact (hCut2_iff i hiLe).mp hC2i
                · rintro ⟨r, hr, hrPos, rfl⟩
                  have hiLe : cuts[r]'hr ≤ k := hCLe _ (List.getElem_mem hr)
                  exact ⟨hiLe, (hCut2_iff _ hiLe).mpr ⟨r, hr, hrPos, rfl⟩⟩
              have hPair1 : cuts2.Pairwise (· < ·) := by
                classical
                unfold cuts2 activePositions; exact List.Pairwise.filter _ List.pairwise_lt_range
              have hPair2 : cuts.tail.Pairwise (· < ·) := by
                have hP : cuts.Pairwise (· < ·) := by
                  classical
                  unfold cuts activePositions; exact List.Pairwise.filter _ List.pairwise_lt_range
                cases hC : cuts with
                | nil => simp
                | cons _ _ => rw [hC, List.pairwise_cons] at hP; exact hP.2
              have hEqSorted : ∀ (A B : List Nat), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
                  (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
                intro A
                induction A with
                | nil =>
                  intro B _ _ hM
                  cases B with
                  | nil => rfl
                  | cons b _ => have := (hM b).mpr List.mem_cons_self; cases this
                | cons a as ihA =>
                  intro B hPA hPB hM
                  cases B with
                  | nil => have := (hM a).mp List.mem_cons_self; cases this
                  | cons b bs =>
                    rw [List.pairwise_cons] at hPA hPB
                    have hab : a = b := by
                      have haB := (hM a).mp List.mem_cons_self
                      have hbA := (hM b).mpr List.mem_cons_self
                      rcases List.mem_cons.mp haB with rfl | habs
                      · rfl
                      · rcases List.mem_cons.mp hbA with rfl | hbas
                        · rfl
                        · have h1 := hPB.1 a habs
                          have h2 := hPA.1 b hbas
                          omega
                    subst hab
                    congr 1
                    apply ihA bs hPA.2 hPB.2
                    intro x
                    constructor
                    · intro hx
                      have hne : x ≠ a := fun h => by have := hPA.1 x hx; omega
                      rcases List.mem_cons.mp ((hM x).mp (List.mem_cons_of_mem _ hx)) with rfl | hxb
                      · exact (hne rfl).elim
                      · exact hxb
                    · intro hx
                      have hne : x ≠ a := fun h => by have := hPB.1 x hx; omega
                      rcases List.mem_cons.mp ((hM x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hxa
                      · exact (hne rfl).elim
                      · exact hxa
              exact hEqSorted cuts2 cuts.tail hPair1 hPair2 hSameMem
            have hCuts2Len : cuts2.length = cuts.length - 1 := by
              rw [hCuts2Eq, List.length_tail]
            have hCuts2Get : ∀ (r : Nat) (hr : r < cuts2.length),
                cuts2[r]'hr = cuts[r + 1]'(by omega) := by
              intro r hr
              have hrT : r < cuts.tail.length := by rw [← hCuts2Eq]; exact hr
              have h1 : cuts2[r]'hr = cuts.tail[r]'hrT := by simp [hCuts2Eq]
              rw [h1, List.getElem_tail]
            -- Every middle segment `w[cuts[r] .. cuts[r+1] - 1]` (for `r < cuts2.length`) evaluates to an element of `T`!
            have hSegInT : ∀ (r : Nat) (hr : r < cuts2.length),
                evalSeg S h w (cuts[r]'(by omega)) (cuts[r + 1]'(by omega) - 1 - cuts[r]'(by omega)) ∈ T_elems := by
              intro r hr
              have hr1 : r < cuts.length := by omega
              have hr2 : r + 1 < cuts.length := by omega
              let pA := cuts[r]'hr1
              let pB := cuts[r + 1]'hr2
              have hpLt : pA < pB := hCSorted r (r + 1) hr1 hr2 (by omega)
              have hCutA := ((hCMem pA).mp (List.getElem_mem hr1)).2
              have hCutB := ((hCMem pB).mp (List.getElem_mem hr2)).2
              have hEndA : w (pB - 1) = a := hCutB.2.2
              have hGt1 : pA < pB - 1 := by
                by_cases hEq : pA = pB - 1
                · exact (hCutA.1 (hEq ▸ hEndA)).elim
                · omega
              have hEqD : pB - 1 - pA = (pB - 2 - pA) + 1 := by omega
              rw [hEqD]
              change S.mul (evalSeg S h w pA (pB - 2 - pA)) (h (w (pA + (pB - 2 - pA) + 1))) ∈ T_elems
              rw [show pA + (pB - 2 - pA) + 1 = pB - 1 by omega, hEndA]
              exact (hMemT _).mpr ⟨_, rfl⟩
            -- Define the `T`-word `vT : Nat → Fin T.size` reading each middle segment!
            let vT : Nat → Fin T.size := fun r =>
              if hr : r < cuts2.length then
                indexOfMem T_elems
                  (evalSeg S h w (cuts[r]'(by omega)) (cuts[r + 1]'(by omega) - 1 - cuts[r]'(by omega)))
                  (hSegInT r hr)
              else ⟨0, T.size_pos⟩
            have hvT_val : ∀ (r : Nat) (hr : r < cuts2.length),
                T_at (vT r) =
                  evalSeg S h w (cuts[r]'(by omega)) (cuts[r + 1]'(by omega) - 1 - cuts[r]'(by omega)) := by
              intro r hr
              simp only [T_at, vT, hr, ↓reduceDIte]
              exact indexOfMem_getElem T_elems _ _
            -- Prove `prev (fBA (T_at t'))` at `cuts2[r]` ↔ `vT r = t'`!
            have hReadT : ∀ (r : Nat) (hr : r < cuts2.length) (t' : Fin T.size),
                pholds w (.prev (fBA (T_at t'))) cuts2[r] ↔ vT r = t' := by
              intro r hr t'
              rw [hCuts2Get r hr]
              have hr1 : r < cuts.length := by omega
              have hr2 : r + 1 < cuts.length := by omega
              let pA := cuts[r]'hr1
              let pB := cuts[r + 1]'hr2
              have hpLt : pA < pB := hCSorted r (r + 1) hr1 hr2 (by omega)
              have hCutA := ((hCMem pA).mp (List.getElem_mem hr1)).2
              have hCutB := ((hCMem pB).mp (List.getElem_mem hr2)).2
              have hEndA : w (pB - 1) = a := hCutB.2.2
              have hNoCutBetween : ∀ i, pA < i → i ≤ pB - 1 → ¬ pholds w Cut i := by
                intro i hi1 hi2 hCuti
                have hiLe : i ≤ k := Nat.le_trans (by omega) (hCLe pB (List.getElem_mem hr2))
                obtain ⟨ri, hri, hEqri⟩ := List.getElem_of_mem ((hCMem i).mpr ⟨hiLe, hCuti⟩)
                have h1 : r < ri := by
                  by_cases hle : ri ≤ r
                  · by_cases hEq : ri = r
                    · subst hEq; omega
                    · have := hCSorted ri r hri hr1 (by omega); omega
                  · omega
                have h2 : ri < r + 1 := by
                  by_cases hge : r + 1 ≤ ri
                  · by_cases hEq : ri = r + 1
                    · subst hEq; omega
                    · have := hCSorted (r + 1) ri hr2 hri (by omega); omega
                  · omega
                omega
              have hSegEq := hfSegOpt_iff w pA (pB - 1) (by omega) hCutA.1 (fun _ => hCutA.2.2) hNoCutBetween (T_at t')
              have hNotBlk : ¬ pholds w (fBlockB (T_at t')) (pB - 1) := fun h => h.1 hEndA
              simp only [fSegOpt, pholds_disj, hNotBlk, false_or] at hSegEq
              simp only [pholds]
              constructor
              · rintro ⟨_, hBA⟩
                have hEv := hSegEq.mp hBA
                apply Fin.ext
                apply getElem_inj_of_nodup hTNd
                change T_at (vT r) = T_at t'
                rw [hvT_val r hr, hEv]
              · intro hEq
                refine ⟨by omega, hSegEq.mpr ?_⟩
                rw [← hvT_val r hr, hEq]
            -- Prove `relMid tMid` holds at `k` ↔ `evalPrefix T id vT (cuts2.length - 1) = tMid`!
            have hRelMid_iff : ∀ tMid : Fin T.size,
                pholds w (relMid tMid) k ↔ evalPrefix T id vT (cuts2.length - 1) = tMid := by
              intro tMid
              have hC2Pos : 0 < cuts2.length := by omega
              let pLast := cuts2[cuts2.length - 1]'(by omega)
              have hpLastMem : pLast ∈ cuts2 := List.getElem_mem _
              obtain ⟨hpLastLe, hCut2Last⟩ := (hC2Mem pLast).mp hpLastMem
              have hNoCut2After : ∀ i, pLast < i → i ≤ k → ¬ pholds w Cut2 i := by
                intro i hi1 hi2 hC2i
                obtain ⟨ri, hri, hEqri⟩ := List.getElem_of_mem ((hC2Mem i).mpr ⟨hi2, hC2i⟩)
                by_cases hlt : ri < cuts2.length - 1
                · have := hC2Sorted ri (cuts2.length - 1) hri (by omega) hlt; omega
                · have hEq : ri = cuts2.length - 1 := by omega
                  subst hEq; omega
              have hRel := relativize_correct w Cut2 (fun t' : Fin T.size => .prev (fBA (T_at t'))) k cuts2
                hC2Sorted
                (fun i hi => ⟨fun hp => (hC2Mem i).mpr ⟨hi, hp⟩, fun hm => ((hC2Mem i).mp hm).2⟩)
                hC2Le vT hReadT (χT tMid) (cuts2.length - 1) (by omega)
              simp only [relMid, pholds]
              constructor
              · rintro ⟨j, hj, ⟨hC2j, hRelj⟩, hAfter⟩
                have hjEq : j = pLast := by
                  by_cases hgt : pLast < j
                  · exact (hNoCut2After j hgt hj hC2j).elim
                  · by_cases hlt : j < pLast
                    · exact (hAfter pLast hlt hpLastLe hCut2Last).elim
                    · omega
                subst hjEq
                exact (hχT tMid vT (cuts2.length - 1)).mp (hRel.mp hRelj)
              · intro hEq
                exact ⟨pLast, hpLastLe, ⟨hCut2Last, hRel.mpr ((hχT tMid vT (cuts2.length - 1)).mpr hEq)⟩,
                  hNoCut2After⟩
            -- Prove telescoping product of middle segments:
            have hMidEval : ∀ (r : Nat) (hr : r < cuts2.length),
                T_at (evalPrefix T id vT r) =
                  evalSeg S h w (cuts[0]'hPosCuts) (cuts[r + 1]'(by omega) - 1 - cuts[0]'hPosCuts) := by
              intro r hr
              induction r with
              | zero =>
                simpa [evalPrefix] using hvT_val 0 hr
              | succ r ihr =>
                have hr' : r < cuts2.length := by omega
                have hSub := subSemigroup_evalPrefix S T_elems hTNd hTNe hTClosed vT (r + 1)
                have hSubPrev := subSemigroup_evalPrefix S T_elems hTNd hTNe hTClosed vT r
                have hStep : T_at (evalPrefix T id vT (r + 1)) =
                    S.mul (T_at (evalPrefix T id vT r)) (T_at (vT (r + 1))) := by
                  change T_elems[(evalPrefix T id vT (r + 1)).val]'(evalPrefix T id vT (r + 1)).isLt = _
                  rw [hSub]
                  change S.mul (evalPrefix S (fun i : Fin T_elems.length => T_elems[i]) vT r) (T_at (vT (r + 1))) = _
                  rw [← hSubPrev]
                rw [hStep, ihr hr', hvT_val (r + 1) hr]
                have hr1 : r + 1 < cuts.length := by omega
                have hr2 : r + 2 < cuts.length := by omega
                have hLt1 : cuts[0]'hPosCuts < cuts[r + 1]'hr1 := hCSorted 0 (r + 1) hPosCuts hr1 (by omega)
                have hLt2 : cuts[r + 1]'hr1 < cuts[r + 2]'hr2 := hCSorted (r + 1) (r + 2) hr1 hr2 (by omega)
                have hEqD : cuts[r + 2]'hr2 - 1 - cuts[0]'hPosCuts =
                    (cuts[r + 1]'hr1 - 1 - cuts[0]'hPosCuts) +
                    (cuts[r + 2]'hr2 - 1 - cuts[r + 1]'hr1) + 1 := by
                  have hCut1 := ((hCMem _).mp (List.getElem_mem hr1)).2
                  have hCut2 := ((hCMem _).mp (List.getElem_mem hr2)).2
                  have hNe1 : cuts[r + 1]'hr1 ≠ cuts[r + 2]'hr2 - 1 := fun h => hCut1.1 (h ▸ hCut2.2.2)
                  have hNe0 : cuts[0]'hPosCuts ≠ cuts[r + 1]'hr1 - 1 := fun h =>
                    ((hCMem _).mp (List.getElem_mem hPosCuts)).2.1 (h ▸ hCut1.2.2)
                  omega
                rw [hEqD, evalSeg_split]
                congr 2; omega
            -- Full 3-way split of `evalPrefix S h w k`!
            let p1 := cuts[0]'hPosCuts
            have hLastLt : cuts.length - 1 < cuts.length := by omega
            let pLast := cuts[cuts.length - 1]'hLastLt
            have hp1Pos : 0 < p1 := ((hCMem p1).mp (List.getElem_mem hPosCuts)).2.2.1
            have hp1LtLast : p1 < pLast := hCSorted 0 (cuts.length - 1) hPosCuts hLastLt (by omega)
            have hpLastLe : pLast ≤ k := hCLe pLast (List.getElem_mem hLastLt)
            have hp1NeLast1 : p1 ≠ pLast - 1 := fun h =>
              ((hCMem p1).mp (List.getElem_mem hPosCuts)).2.1
                (h ▸ ((hCMem pLast).mp (List.getElem_mem hLastLt)).2.2.2)
            have hSplit3 : evalPrefix S h w k =
                S.mul (S.mul (evalPrefix S h w (p1 - 1))
                             (T_at (evalPrefix T id vT (cuts2.length - 1))))
                      (evalSeg S h w pLast (k - pLast)) := by
              have hMidLast := hMidEval (cuts2.length - 1) (by omega)
              have hIdxEq : (cuts2.length - 1) + 1 = cuts.length - 1 := by omega
              simp only [hIdxEq] at hMidLast
              rw [hMidLast]
              rw [← evalSeg_zero_eq_evalPrefix, ← evalSeg_zero_eq_evalPrefix]
              have hEq1 : k = (pLast - 1) + (k - pLast) + 1 := by omega
              have hEq2 : pLast - 1 = (p1 - 1) + (pLast - 1 - p1) + 1 := by omega
              conv => lhs; rw [hEq1]
              rw [evalSeg_split, show 0 + (pLast - 1) + 1 = pLast by omega]
              congr 1
              conv => lhs; rw [hEq2]
              rw [evalSeg_split, show 0 + (p1 - 1) + 1 = p1 by omega]
            simp only [fCase0, fCase1, fCase2, pholds, hEvCut, hEvCut2, not_true_eq_false,
              false_and, true_and, false_or, pholds_orList]
            rw [hSplit3]
            constructor
            · rintro ⟨f, hf, hfk⟩
              obtain ⟨s1, _, hf1⟩ := List.mem_flatMap.mp hf
              obtain ⟨tMid, _, hf2⟩ := List.mem_flatMap.mp hf1
              obtain ⟨sLast, _, hfEq⟩ := List.mem_filterMap.mp hf2
              split at hfEq
              · rename_i hMulEq
                injection hfEq with hEqF; subst hEqF
                have h1 := (hFirstPiece hPosCuts s1).mp hfk.1
                have h2 := (hRelMid_iff tMid).mp hfk.2.1
                have h3 := (hLastPiece hPosCuts sLast).mp hfk.2.2
                rw [h1, h2, h3, hMulEq]
              · cases hfEq
            · intro hEq
              let s1 := evalPrefix S h w (p1 - 1)
              let tMid := evalPrefix T id vT (cuts2.length - 1)
              let sLast := evalSeg S h w pLast (k - pLast)
              refine ⟨.conj (eventuallyPast (.conj Cut1 (.prev (fNoCut s1))))
                            (.conj (relMid tMid) (fSegOpt sLast)), ?_, ?_⟩
              · apply List.mem_flatMap.mpr
                refine ⟨s1, List.mem_finRange s1, List.mem_flatMap.mpr ⟨tMid, List.mem_finRange tMid,
                  List.mem_filterMap.mpr ⟨sLast, List.mem_finRange sLast, ?_⟩⟩⟩
                simp only [s1, tMid, sLast, hEq, ↓reduceIte]
              · exact ⟨(hFirstPiece hPosCuts s1).mpr rfl, (hRelMid_iff tMid).mpr rfl,
                  (hLastPiece hPosCuts sLast).mpr rfl⟩

/-! ### 6. Finite Aperiodic DFA → Pure-Past LTL -/

/-- A finite deterministic transition system over alphabet `Fin m` whose transition semigroup is aperiodic. -/
structure AperiodicDFA (m : Nat) where
  numStates : Nat
  numStates_pos : 0 < numStates
  step : Fin numStates → Fin m → Fin numStates
  aperiodic : ∃ N : Nat, ∀ (u : List (Fin m)), u ≠ [] → ∀ q : Fin numStates,
    let runU (x : Fin numStates) := u.foldl step x
    iter runU (N + 2) q = iter runU (N + 1) q

namespace AperiodicDFA

/-- Run `D` on a nonempty prefix `w[0..k]` starting from `q0`. -/
def runPrefix {m : Nat} (D : AperiodicDFA m) (q0 : Fin D.numStates) (w : Nat → Fin m) :
    Nat → Fin D.numStates
  | 0 => D.step q0 (w 0)
  | k + 1 => D.step (runPrefix D q0 w k) (w (k + 1))

/-- Represent a transformation `Fin Q → Fin Q` as a `List (Fin Q)` of length `Q` (with `DecidableEq`!). -/
private abbrev Trans (Q : Nat) := { xs : List (Fin Q) // xs.length = Q }

private def transOfFn {Q : Nat} (f : Fin Q → Fin Q) : Trans Q :=
  ⟨(List.finRange Q).map f, by simp⟩

private def transApply {Q : Nat} (t : Trans Q) (q : Fin Q) : Fin Q :=
  t.val[q.val]'(t.property.symm ▸ q.isLt)

private theorem transApply_ofFn {Q : Nat} (f : Fin Q → Fin Q) (q : Fin Q) :
    transApply (transOfFn f) q = f q := by
  simp [transApply, transOfFn]

private def transComp {Q : Nat} (t1 t2 : Trans Q) : Trans Q :=
  transOfFn (fun q => transApply t2 (transApply t1 q))

private theorem transApply_comp {Q : Nat} (t1 t2 : Trans Q) (q : Fin Q) :
    transApply (transComp t1 t2) q = transApply t2 (transApply t1 q) :=
  transApply_ofFn _ q

private theorem trans_ext {Q : Nat} {t1 t2 : Trans Q}
    (h : ∀ q : Fin Q, transApply t1 q = transApply t2 q) : t1 = t2 := by
  apply Subtype.ext
  apply List.ext_getElem (t1.property.trans t2.property.symm)
  intro i hi1 _
  exact h ⟨i, t1.property ▸ hi1⟩

private theorem transComp_assoc {Q : Nat} (t1 t2 t3 : Trans Q) :
    transComp (transComp t1 t2) t3 = transComp t1 (transComp t2 t3) := by
  apply trans_ext; intro q; simp only [transApply_comp]

/-- Enumerate all lists of length `k` over `Fin Q`. -/
private def allLists (Q : Nat) : Nat → List (List (Fin Q))
  | 0 => [[]]
  | k + 1 => (List.finRange Q).flatMap fun q => (allLists Q k).map (fun xs => q :: xs)

private theorem mem_allLists (Q : Nat) : ∀ (k : Nat) (xs : List (Fin Q)),
    xs.length = k → xs ∈ allLists Q k := by
  intro k
  induction k with
  | zero =>
    intro xs hLen
    have := List.eq_nil_of_length_eq_zero hLen; subst this; simp [allLists]
  | succ k ih =>
    intro xs hLen
    cases xs with
    | nil => simp at hLen
    | cons q rest =>
      simp only [List.length_cons] at hLen
      exact List.mem_flatMap.mpr ⟨q, List.mem_finRange q,
        List.mem_map.mpr ⟨rest, ih rest (by omega), rfl⟩⟩

private theorem nodup_trans_length_le {Q : Nat} (L : List (Trans Q)) (hNd : L.Nodup) :
    L.length ≤ (allLists Q Q).length := by
  have hMapNd : (L.map Subtype.val).Nodup := by
    induction L with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      simp only [List.map_cons, List.nodup_cons] at hNd ⊢
      refine ⟨fun h => hNd.1 ?_, ih hNd.2⟩
      obtain ⟨b, hb, hEq⟩ := List.mem_map.mp h
      exact (Subtype.ext hEq) ▸ hb
  have hSub : ∀ xs ∈ L.map Subtype.val, xs ∈ allLists Q Q := by
    intro xs hxs
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hxs
    exact mem_allLists Q Q t.val t.property
  simpa only [List.length_map] using nodup_length_le_of_subset hMapNd hSub

/-- One closure step of the generated transition semigroup. -/
private def genStep {Q : Nat} (gens : List (Trans Q)) (cur : List (Trans Q)) : List (Trans Q) :=
  dedup (cur ++ cur.flatMap fun t => gens.map fun g => transComp t g)

private def genIter {Q : Nat} (gens : List (Trans Q)) : Nat → List (Trans Q)
  | 0 => dedup gens
  | k + 1 => genStep gens (genIter gens k)

private theorem genIter_nodup {Q : Nat} (gens : List (Trans Q)) :
    ∀ k, (genIter gens k).Nodup
  | 0 => nodup_dedup _
  | _ + 1 => nodup_dedup _

private theorem genIter_sub {Q : Nat} (gens : List (Trans Q)) (k : Nat) :
    ∀ t ∈ genIter gens k, t ∈ genIter gens (k + 1) := fun t ht =>
  mem_dedup.mpr (List.mem_append_left _ ht)

private theorem genIter_length_le {Q : Nat} (gens : List (Trans Q)) (k : Nat) :
    (genIter gens k).length ≤ (genIter gens (k + 1)).length :=
  nodup_length_le_of_subset (genIter_nodup gens k) (genIter_sub gens k)

private theorem genIter_fixpoint {Q : Nat} (gens : List (Trans Q)) :
    ∃ K, ∀ t ∈ genIter gens K, ∀ g ∈ gens, transComp t g ∈ genIter gens K := by
  let M := (allLists Q Q).length
  have hEx : ∃ K ≤ M, (genIter gens (K + 1)).length = (genIter gens K).length := by
    exact Classical.byContradiction (fun hno => by
      have hInc : ∀ k, k ≤ M + 1 → k ≤ (genIter gens k).length := by
        intro k
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          have hLe := genIter_length_le gens k
          have hNe : (genIter gens (k + 1)).length ≠ (genIter gens k).length :=
            fun hEq => hno ⟨k, by omega, hEq⟩
          omega
      have hBig := hInc (M + 1) (Nat.le_refl _)
      have hBound := nodup_trans_length_le (genIter gens (M + 1)) (genIter_nodup gens (M + 1))
      omega)
  obtain ⟨K, _, hLenEq⟩ := hEx
  refine ⟨K, fun t ht g hg => ?_⟩
  have hInNext : transComp t g ∈ genIter gens (K + 1) :=
    mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨g, hg, rfl⟩⟩))
  exact Classical.byContradiction (fun hNotIn => by
    have hSub : ∀ z ∈ genIter gens K, z ∈ (genIter gens (K + 1)).filter (fun w => decide (w ≠ transComp t g)) := fun z hz =>
      List.mem_filter.mpr ⟨genIter_sub gens K z hz, decide_eq_true (fun hEq => hNotIn (hEq ▸ hz))⟩
    have hLe := nodup_length_le_of_subset (genIter_nodup gens K) hSub
    have hLt := filter_ne_length_lt hInNext
    omega)

/-- Main DFA theorem: for any `AperiodicDFA m` and any `q0 q`, there is a `PastForm (Fin m)`
    recognizing `D.runPrefix q0 w k = q`. -/
theorem aperiodic_dfa_past_form {m : Nat} (D : AperiodicDFA m) (q0 q : Fin D.numStates) :
    ∃ φ : PastForm (Fin m), ∀ (w : Nat → Fin m) (k : Nat),
      pholds w φ k ↔ D.runPrefix q0 w k = q := by
  by_cases hm0 : m = 0
  · subst hm0; exact ⟨.bot, fun w _ => Fin.elim0 (w 0)⟩
  · have hmPos : 0 < m := by omega
    let stepTrans (a : Fin m) : Trans D.numStates := transOfFn (fun st => D.step st a)
    let gens : List (Trans D.numStates) := (List.finRange m).map stepTrans
    obtain ⟨K, hFix⟩ := genIter_fixpoint gens
    let elems := genIter gens K
    have hNd : elems.Nodup := genIter_nodup gens K
    have hGensSub : ∀ g ∈ gens, g ∈ elems := by
      have h0 : ∀ k, ∀ g ∈ gens, g ∈ genIter gens k := by
        intro k
        induction k with
        | zero => intro g hg; exact mem_dedup.mpr hg
        | succ k ih => intro g hg; exact genIter_sub gens k g (ih g hg)
      exact h0 K
    have hNe : elems ≠ [] := by
      intro hNil
      have hMem : stepTrans ⟨0, hmPos⟩ ∈ elems :=
        hGensSub _ (List.mem_map.mpr ⟨⟨0, hmPos⟩, List.mem_finRange _, rfl⟩)
      rw [hNil] at hMem; cases hMem
    have hFromWord : ∀ k, ∀ t ∈ genIter gens k,
        ∃ u : List (Fin m), u ≠ [] ∧ ∀ st, transApply t st = u.foldl D.step st := by
      intro k
      induction k with
      | zero =>
        intro t ht
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp (mem_dedup.mp ht)
        exact ⟨[a], by simp, fun st => transApply_ofFn _ st⟩
      | succ k ih =>
        intro t ht
        rcases List.mem_append.mp (mem_dedup.mp ht) with hOld | hNew
        · exact ih t hOld
        · obtain ⟨t0, ht0, hMap⟩ := List.mem_flatMap.mp hNew
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hMap
          obtain ⟨u, huNe, huEq⟩ := ih t0 ht0
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
          refine ⟨u ++ [a], by simp [huNe], fun st => ?_⟩
          rw [transApply_comp, huEq, transApply_ofFn, List.foldl_append]
          rfl
    have hClosed : ∀ t1 ∈ elems, ∀ t2 ∈ elems, transComp t1 t2 ∈ elems := by
      intro t1 ht1 t2 ht2
      obtain ⟨u, huNe, huEq⟩ := hFromWord K t2 ht2
      have hStepList : ∀ (v : List (Fin m)), v ≠ [] → ∀ t ∈ elems,
          transOfFn (fun st => v.foldl D.step (transApply t st)) ∈ elems := by
        intro v
        induction v with
        | nil => intro h; exact (h rfl).elim
        | cons a rest ihv =>
          intro _ t ht
          have h1 : transComp t (stepTrans a) ∈ elems :=
            hFix t ht (stepTrans a) (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)
          cases rest with
          | nil =>
            have hEq : transOfFn (fun st => [a].foldl D.step (transApply t st)) = transComp t (stepTrans a) := by
              apply trans_ext; intro st; simp [transApply_ofFn, transApply_comp, stepTrans]
            exact hEq ▸ h1
          | cons b rest' =>
            have h2 := ihv (by simp) (transComp t (stepTrans a)) h1
            have hEq : transOfFn (fun st => (a :: b :: rest').foldl D.step (transApply t st)) =
                transOfFn (fun st => (b :: rest').foldl D.step (transApply (transComp t (stepTrans a)) st)) := by
              apply trans_ext; intro st; simp [transApply_ofFn, transApply_comp, stepTrans]
            exact hEq ▸ h2
      have hEq : transComp t1 t2 = transOfFn (fun st => u.foldl D.step (transApply t1 st)) := by
        apply trans_ext; intro st; simp [transApply_comp, transApply_ofFn, huEq]
      exact hEq ▸ hStepList u huNe t1 ht1
    let idxOf (t : Trans D.numStates) (ht : t ∈ elems) : Fin elems.length :=
      FinSemigroup.indexOfMem elems t ht
    have hIdxGet (t : Trans D.numStates) (ht : t ∈ elems) : elems[idxOf t ht] = t :=
      FinSemigroup.indexOfMem_getElem_fin elems t ht
    let mulIdx (i j : Fin elems.length) : Fin elems.length :=
      idxOf (transComp elems[i] elems[j])
        (hClosed elems[i] (List.getElem_mem i.isLt) elems[j] (List.getElem_mem j.isLt))
    have hMulGet (i j : Fin elems.length) : elems[mulIdx i j] = transComp elems[i] elems[j] :=
      hIdxGet _ _
    have hPowIter : ∀ (i : Fin elems.length) (k : Nat) (st : Fin D.numStates),
        transApply elems[sgPow mulIdx i k] st =
          iter (transApply elems[i]) (k + 1) st := by
      intro i k
      induction k with
      | zero => intro st; rfl
      | succ k ih =>
        intro st
        change transApply elems[mulIdx (sgPow mulIdx i k) i] st = _
        rw [hMulGet, transApply_comp, ih]
        rfl
    obtain ⟨N, hApD⟩ := D.aperiodic
    have hSG : ∃ (S : FinSemigroup) (h : Fin m → Fin S.size) (out : Fin S.size → Fin D.numStates),
        ∀ (w : Nat → Fin m) (k : Nat), out (evalPrefix S h w k) = D.runPrefix q0 w k := by
      let S : FinSemigroup :=
        { size := elems.length
          size_pos := List.length_pos_iff.mpr hNe
          mul := mulIdx
          mul_assoc := fun x y z => by
            apply Fin.ext
            apply FinSemigroup.getElem_inj_of_nodup hNd
            change elems[mulIdx (mulIdx x y) z] = elems[mulIdx x (mulIdx y z)]
            rw [hMulGet, hMulGet, hMulGet, hMulGet, transComp_assoc]
          aperiodic := ⟨N, fun x => by
            obtain ⟨u, huNe, huEq⟩ := hFromWord K elems[x] (List.getElem_mem x.isLt)
            apply Fin.ext
            apply FinSemigroup.getElem_inj_of_nodup hNd
            apply trans_ext; intro st
            change transApply elems[sgPow mulIdx x (N + 1)] st = transApply elems[sgPow mulIdx x N] st
            rw [hPowIter x (N + 1) st, hPowIter x N st]
            have hFunEq : transApply elems[x] = (fun s => u.foldl D.step s) := funext huEq
            rw [hFunEq]
            exact hApD u huNe st⟩ }
      let h : Fin m → Fin S.size := fun a =>
        idxOf (stepTrans a) (hGensSub _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
      let atE (i : Fin S.size) : Trans D.numStates := elems[i.val]'i.isLt
      have hEvalRun : ∀ (w : Nat → Fin m) (k : Nat) (st : Fin D.numStates),
          transApply (atE (evalPrefix S h w k)) st = D.runPrefix st w k := by
        intro w k
        induction k with
        | zero =>
          intro st
          have h0 : atE (evalPrefix S h w 0) = stepTrans (w 0) :=
            FinSemigroup.indexOfMem_getElem elems _ _
          rw [h0]; exact transApply_ofFn _ st
        | succ k ih =>
          intro st
          have h1 : atE (evalPrefix S h w (k + 1)) =
              transComp (atE (evalPrefix S h w k)) (atE (h (w (k + 1)))) :=
            FinSemigroup.indexOfMem_getElem elems _ _
          have h2 : atE (h (w (k + 1))) = stepTrans (w (k + 1)) :=
            FinSemigroup.indexOfMem_getElem elems _ _
          rw [h1, h2, transApply_comp, ih]
          exact transApply_ofFn _ _
      exact ⟨S, h, fun s => transApply (atE s) q0, fun w k => hEvalRun w k q0⟩
    obtain ⟨S, h, out, hOut⟩ := hSG
    let goodS : List (Fin S.size) := (List.finRange S.size).filter (fun s => decide (out s = q))
    let φS (s : Fin S.size) : PastForm (Fin m) :=
      Classical.choose (wilke_semigroup S.size m S (Nat.le_refl _) h s)
    have hφS (s : Fin S.size) : ∀ w k, pholds w (φS s) k ↔ evalPrefix S h w k = s :=
      Classical.choose_spec (wilke_semigroup S.size m S (Nat.le_refl _) h s)
    refine ⟨orList (goodS.map φS), fun w k => ?_⟩
    rw [pholds_orList]
    constructor
    · rintro ⟨f, hf, hfk⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
      have hsQ : out s = q := of_decide_eq_true (List.mem_filter.mp hs).2
      rw [← hOut w k, (hφS s w k).mp hfk, hsQ]
    · intro hEq
      let s : Fin S.size := evalPrefix S h w k
      have hsGood : s ∈ goodS := List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true (by
        rw [hOut w k]; exact hEq)⟩
      exact ⟨φS s, List.mem_map.mpr ⟨s, hsGood, rfl⟩, (hφS s w k).mpr rfl⟩

end AperiodicDFA

/-! ### 7. Encoding `Fin (2^numAtoms)` Letters in `Formula n` and Converting to `HistoryTests.Test n` -/

section BridgeToObjectLanguage
variable {n : Nat}
local notation "F" => Formula n

/-- Extract bit `p` of a natural number `code`. -/
def bitOf (code p : Nat) : Bool := (code / (2 ^ p)) % 2 == 1

/-- Encode a word's truth values on atoms `0 .. numAtoms-1` at position `k` as `Fin (2^numAtoms)`. -/
noncomputable def wordLetter : (numAtoms : Nat) → Word → Nat → Fin (2 ^ numAtoms)
  | 0, _, _ => ⟨0, by simp⟩
  | m + 1, w, k =>
    let prev := wordLetter m w k
    let b : Nat := @ite _ (w k m) (Classical.propDecidable _) 1 0
    ⟨prev.val + b * (2 ^ m), by
      have hp := prev.isLt
      have hPow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      by_cases h : w k m <;> simp [b, h] <;> omega⟩

theorem bitOf_wordLetter (numAtoms : Nat) (w : Word) (k : Nat) :
    ∀ p, p < numAtoms → (bitOf (wordLetter numAtoms w k).val p = true ↔ w k p) := by
  classical
  induction numAtoms with
  | zero => intro p hp; omega
  | succ m ih =>
    intro p hp
    unfold wordLetter
    dsimp only
    let prev := wordLetter m w k
    have hPrevLt : prev.val < 2 ^ m := prev.isLt
    by_cases hEq : p = m
    · subst hEq
      unfold bitOf
      by_cases hwm : w k p
      · simp only [hwm, ↓reduceIte, Nat.one_mul, iff_true]
        have hDiv : ((wordLetter p w k).val + 2 ^ p) / 2 ^ p = 1 := by
          have hPos : 0 < 2 ^ p := Nat.pow_pos (by omega)
          rw [Nat.add_div_right _ hPos, Nat.div_eq_of_lt hPrevLt]
        simp [hDiv]
      · simp only [hwm, ↓reduceIte, Nat.zero_mul, Nat.add_zero, iff_false]
        rw [Nat.div_eq_of_lt hPrevLt]; simp
    · have hpLt : p < m := by omega
      have hDivPow : 2 ^ p ∣ 2 ^ m := Nat.pow_dvd_pow 2 (Nat.le_of_lt hpLt)
      have h2Div : 2 ∣ 2 ^ m / 2 ^ p := by
        have hPow : 2 ^ m = 2 ^ p * 2 ^ (m - p) := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hpLt)]
        rw [hPow, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
        have hSub : m - p = (m - p - 1) + 1 := by omega
        rw [hSub, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      have hBitEq : ∀ pv : Nat, bitOf (pv + (@ite _ (w k m) (Classical.propDecidable _) 1 0) * 2 ^ m) p = bitOf pv p := by
        intro pv
        unfold bitOf
        by_cases hwm : w k m
        · simp only [hwm, ↓reduceIte, Nat.one_mul]
          obtain ⟨q, hq⟩ := hDivPow
          have hPos : 0 < 2 ^ p := Nat.pow_pos (by omega)
          have hQEven : q % 2 = 0 := by
            have : 2 ^ m / 2 ^ p = q := by rw [hq, Nat.mul_div_cancel_left _ hPos]
            rw [← this]; exact Nat.mod_eq_zero_of_dvd h2Div
          rw [hq, Nat.mul_comm (2 ^ p) q, Nat.add_mul_div_right _ _ hPos, Nat.add_mod, hQEven]
          simp
        · simp [hwm]
      rw [hBitEq prev.val]
      exact ih p hpLt

/-- Helper building the conjunction matching bits `0 .. m-1` of `code`. -/
def letterFormulaGo (code : Nat) : Nat → F
  | 0 => Expr.top
  | m + 1 =>
    let lit : F := if bitOf code m then .atom m else .neg (.atom m)
    .conj (letterFormulaGo code m) lit

/-- Formula matching a specific `code : Fin (2^numAtoms)` on atoms `0 .. numAtoms-1`. -/
def letterFormula (numAtoms : Nat) (code : Fin (2 ^ numAtoms)) : F :=
  letterFormulaGo code.val numAtoms

theorem letterFormula_purePast (numAtoms : Nat) (code : Fin (2 ^ numAtoms)) :
    LinearWords.PurePast (letterFormula (n := n) numAtoms code) := by
  unfold letterFormula
  have hGo : ∀ m, LinearWords.PurePast (letterFormulaGo (n := n) code.val m) := by
    intro m
    induction m with
    | zero => exact .neg .bot
    | succ m ih =>
      unfold letterFormulaGo
      refine .both ih ?_
      split
      · exact .atom m
      · exact .neg (.atom m)
  exact hGo numAtoms

theorem letterFormula_atoms (numAtoms : Nat) (code : Fin (2 ^ numAtoms)) :
    ∀ p ∈ LinearWords.atoms (letterFormula (n := n) numAtoms code), p < numAtoms := by
  unfold letterFormula
  have hGo : ∀ m p, p ∈ LinearWords.atoms (letterFormulaGo (n := n) code.val m) → p < m := by
    intro m
    induction m with
    | zero => intro p hp; simp [letterFormulaGo, Expr.top, LinearWords.atoms] at hp
    | succ m ih =>
      intro p hp
      simp only [letterFormulaGo, LinearWords.atoms, List.mem_append] at hp
      rcases hp with h1 | h2
      · have := ih p h1; omega
      · split at h2 <;> simp [LinearWords.atoms] at h2 <;> omega
  exact hGo numAtoms

theorem letterFormula_holds (numAtoms : Nat) (code : Fin (2 ^ numAtoms)) (w : Word) (k : Nat) :
    LinearWords.holds w (letterFormula (n := n) numAtoms code) k ↔ wordLetter numAtoms w k = code := by
  have hGo : ∀ m, LinearWords.holds w (letterFormulaGo (n := n) code.val m) k ↔
      ∀ p, p < m → (bitOf code.val p = true ↔ w k p) := by
    intro m
    induction m with
    | zero =>
      simp only [letterFormulaGo, holds_top, true_iff]
      intro p hp; omega
    | succ m ih =>
      simp only [letterFormulaGo, LinearWords.holds, ih]
      constructor
      · rintro ⟨hPrev, hM⟩ p hp
        by_cases hEq : p = m
        · subst hEq
          cases hb : bitOf code.val p
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, LinearWords.holds] at hM
            simp [hM]
          · simp only [hb, ↓reduceIte, LinearWords.holds] at hM
            simp [hM]
        · exact hPrev p (by omega)
      · intro hAll
        refine ⟨fun p hp => hAll p (by omega), ?_⟩
        have hm := hAll m (Nat.lt_succ_self m)
        cases hb : bitOf code.val m
        · simp only [hb, Bool.false_eq_true, false_iff] at hm
          simp [LinearWords.holds, hm]
        · simp only [hb, true_iff] at hm
          simp [LinearWords.holds, hm]
  rw [letterFormula, hGo numAtoms]
  constructor
  · intro hBits
    -- Two numbers `< 2^numAtoms` with identical bits `< numAtoms` are equal!
    have hEqVal : ∀ m (x y : Nat), x < 2 ^ m → y < 2 ^ m →
        (∀ p, p < m → bitOf x p = bitOf y p) → x = y := by
      intro m
      induction m with
      | zero => intro x y hx hy _; simp at hx hy; omega
      | succ m ihm =>
        intro x y hx hy hB
        have hPow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have hx2 : x / 2 < 2 ^ m := by omega
        have hy2 : y / 2 < 2 ^ m := by omega
        have hDivEq : x / 2 = y / 2 := ihm (x / 2) (y / 2) hx2 hy2 (fun p hp => by
          have h1 := hB (p + 1) (by omega)
          unfold bitOf at h1 ⊢
          simp only [Nat.pow_succ, Nat.mul_comm (2 ^ p) 2, ← Nat.div_div_eq_div_mul] at h1
          exact h1)
        have hModEq : x % 2 = y % 2 := by
          have h0 := hB 0 (by omega)
          unfold bitOf at h0
          simp only [Nat.pow_zero, Nat.div_one] at h0
          have hx0 : x % 2 = 0 ∨ x % 2 = 1 := by omega
          have hy0 : y % 2 = 0 ∨ y % 2 = 1 := by omega
          rcases hx0 with hx0 | hx0 <;> rcases hy0 with hy0 | hy0 <;> simp [hx0, hy0] at h0 ⊢
        omega
    apply Fin.ext
    apply hEqVal numAtoms _ _ (wordLetter numAtoms w k).isLt code.isLt
    intro p hp
    have h1 := bitOf_wordLetter numAtoms w k p hp
    have h2 := hBits p hp
    cases hb1 : bitOf (wordLetter numAtoms w k).val p <;> cases hb2 : bitOf code.val p
    · rfl
    · exfalso; rw [hb2] at h2; rw [hb1] at h1; exact Bool.false_ne_true (h1.mpr (h2.mp rfl))
    · exfalso; rw [hb1] at h1; rw [hb2] at h2; exact Bool.false_ne_true (h2.mpr (h1.mp rfl))
    · rfl
  · rintro rfl p hp
    exact bitOf_wordLetter numAtoms w k p hp

/-- Translate `PastForm (Fin (2^numAtoms))` into a `LinearWords.PurePast` `Formula n`. -/
def pastFormToFormula (numAtoms : Nat) : PastForm (Fin (2 ^ numAtoms)) → F
  | .letter c => letterFormula numAtoms c
  | .bot => .bot
  | .neg f => .neg (pastFormToFormula numAtoms f)
  | .conj f g => .conj (pastFormToFormula numAtoms f) (pastFormToFormula numAtoms g)
  | .prev f => .previous (pastFormToFormula numAtoms f)
  | .since f g => .since (pastFormToFormula numAtoms f) (pastFormToFormula numAtoms g)

theorem pastFormToFormula_purePast (numAtoms : Nat) (f : PastForm (Fin (2 ^ numAtoms))) :
    LinearWords.PurePast (pastFormToFormula (n := n) numAtoms f) := by
  induction f with
  | letter c => exact letterFormula_purePast numAtoms c
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .both ia ib
  | prev _ ih => exact .prior ih
  | since _ _ ia ib => exact .since ia ib

theorem pastFormToFormula_atoms (numAtoms : Nat) (f : PastForm (Fin (2 ^ numAtoms))) :
    ∀ p ∈ LinearWords.atoms (pastFormToFormula (n := n) numAtoms f), p < numAtoms := by
  induction f with
  | letter c => exact letterFormula_atoms numAtoms c
  | bot => intro p hp; simp [pastFormToFormula, LinearWords.atoms] at hp
  | neg _ ih | prev _ ih => exact ih
  | conj _ _ ia ib | since _ _ ia ib =>
    intro p hp
    simp only [pastFormToFormula, LinearWords.atoms, List.mem_append] at hp
    exact hp.elim (ia p) (ib p)

theorem pastFormToFormula_holds (numAtoms : Nat) (f : PastForm (Fin (2 ^ numAtoms))) (w : Word) (k : Nat) :
    LinearWords.holds w (pastFormToFormula (n := n) numAtoms f) k ↔
      pholds (wordLetter numAtoms w) f k := by
  induction f generalizing k with
  | letter c => exact letterFormula_holds numAtoms c w k
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih k)
  | conj _ _ ia ib => exact and_congr (ia k) (ib k)
  | prev _ ih => exact and_congr Iff.rfl (ih (k - 1))
  | since _ _ ia ib =>
    simp only [pastFormToFormula, LinearWords.holds, pholds, ia, ib]

/-- Corollary: for any `AperiodicDFA (2^numAtoms)` and `q0 q`, there is a `LinearWords.PurePast`
    formula with all atoms `< numAtoms` recognizing `D.runPrefix q0 (wordLetter numAtoms w) k = q`. -/
theorem aperiodic_dfa_purePast (numAtoms : Nat) (D : AperiodicDFA (2 ^ numAtoms))
    (q0 q : Fin D.numStates) :
    ∃ f : F, LinearWords.PurePast f ∧
      (∀ p ∈ LinearWords.atoms f, p < numAtoms) ∧
      (∀ w k, LinearWords.holds w f k ↔ D.runPrefix q0 (wordLetter numAtoms w) k = q) := by
  obtain ⟨φ, hφ⟩ := AperiodicDFA.aperiodic_dfa_past_form D q0 q
  refine ⟨pastFormToFormula numAtoms φ, pastFormToFormula_purePast numAtoms φ,
    pastFormToFormula_atoms numAtoms φ, fun w k => ?_⟩
  rw [pastFormToFormula_holds, hφ]

/-! ### 8. Converting `LinearWords.PurePast` to `HistoryTests.Test n` -/

/-- Convert a `LinearWords.PurePast` formula into a `HistoryTests.Test n` whose leaves all lie in `inputs`,
    using `a0 ∈ inputs` to encode `bot` as `a0 ∧ ¬a0`. -/
def purePastToTest (inputs : List (Formula.State n)) (a0 : Formula.State n) : F → Test n
  | .atom p => .leaf (inputs.getD p a0)
  | .bot => .both (.leaf a0) (.negative (.leaf a0))
  | .neg a => .negative (purePastToTest inputs a0 a)
  | .conj a b => .both (purePastToTest inputs a0 a) (purePastToTest inputs a0 b)
  | .previous a => .yesterday (purePastToTest inputs a0 a)
  | .since a b => .since (purePastToTest inputs a0 a) (purePastToTest inputs a0 b)
  | _ => .both (.leaf a0) (.negative (.leaf a0))

theorem purePastToTest_leaves (inputs : List (Formula.State n)) (a0 : Formula.State n)
    (ha0 : a0 ∈ inputs) {f : F} (hp : LinearWords.PurePast f) :
    ∀ g ∈ (purePastToTest inputs a0 f).leaves, g ∈ inputs := by
  induction hp with
  | atom p =>
    intro g hg
    simp only [purePastToTest, Test.leaves, List.mem_singleton] at hg
    subst hg
    unfold List.getD
    cases hGet : inputs[p]? with
    | none => exact ha0
    | some x => exact List.mem_of_getElem? hGet
  | bot =>
    intro g hg
    simp only [purePastToTest, Test.leaves, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | rfl <;> exact ha0
  | neg _ ih | prior _ ih => exact ih
  | both _ _ ia ib | since _ _ ia ib =>
    intro g hg
    simp only [purePastToTest, Test.leaves, List.mem_append] at hg
    exact hg.elim (ia g) (ib g)

theorem purePastToTest_proves_iff (inputs : List (Formula.State n)) (a0 : Formula.State n)
    {f : F} (hp : LinearWords.PurePast f)
    (hBound : ∀ p ∈ LinearWords.atoms f, p < inputs.length) :
    Proves (iffF (purePastToTest inputs a0 f).state.val
      (f.subst (fun i => (inputs.getD i ⟨.bot, rfl⟩).val))) := by
  have hPath : Proves (iffF (purePastToTest inputs a0 f).path
      (f.subst (fun i => (inputs.getD i ⟨.bot, rfl⟩).val))) := by
    induction hp with
    | atom p =>
      have hpLt : p < inputs.length := hBound p (by simp [LinearWords.atoms])
      have hEq : inputs.getD p a0 = inputs.getD p ⟨.bot, rfl⟩ := by
        simp [List.getD, List.getElem?_eq_getElem hpLt]
      simp only [purePastToTest, Test.path, Expr.subst, hEq]
      exact tautology _ (by simp)
    | bot =>
      simp only [purePastToTest, Test.path, Expr.subst]
      exact tautology _ (by simp)
    | neg _ ih =>
      simp only [purePastToTest, Test.path, Expr.subst]
      exact fromOne (ih hBound) (fun _ h => (eval_iffF ..).mpr (not_congr ((eval_iffF ..).mp h)))
    | both _ _ ia ib =>
      simp only [purePastToTest, Test.path, Expr.subst]
      exact fromTwo (ia (fun p hp => hBound p (List.mem_append_left _ hp)))
        (ib (fun p hp => hBound p (List.mem_append_right _ hp)))
        (fun _ h1 h2 => (eval_iffF ..).mpr (and_congr ((eval_iffF ..).mp h1) ((eval_iffF ..).mp h2)))
    | prior _ ih =>
      simp only [purePastToTest, Test.path, Expr.subst]
      have hIff := ih hBound
      have h1 := TemporalDerivations.mapY (iff_mp hIff)
      have h2 := TemporalDerivations.mapY (iff_mpr hIff)
      exact iff_intro h1 h2
    | @since a b _ _ ia ib =>
      simp only [purePastToTest, Test.path, Expr.subst]
      have h1 := ia (fun p hp => hBound p (List.mem_append_left _ hp))
      have h2 := ib (fun p hp => hBound p (List.mem_append_right _ hp))
      apply TemporalDerivations.inferPast ⟨11, by simp [Calculus.pastRules]⟩
        [(purePastToTest inputs a0 a).path, a.subst (fun i => (inputs.getD i ⟨.bot, rfl⟩).val),
         (purePastToTest inputs a0 b).path, b.subst (fun i => (inputs.getD i ⟨.bot, rfl⟩).val)]
      intro premise mem
      change premise ∈ [_, _] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact h1
      · exact h2
  exact iff_trans (iff_symm (purePastToTest inputs a0 f).equivalent) hPath

end BridgeToObjectLanguage

end ATLstarPast.AperiodicPast
