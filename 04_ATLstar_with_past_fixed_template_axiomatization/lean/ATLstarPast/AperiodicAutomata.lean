import ATLstarPast.AperiodicDMA
import ATLstarPast.LinearSeparation
import ATLstarPast.TruthAndOrigComplete

/-! Section 6 & Appendix A.3 of the paper:
    - Pure-future residual formulas `ρ_i` for an aperiodic DPA (`ADPA`) via Gabbay separation
      at position `0` (`LinearSeparation.pureFutureAtZero`)
    - Order monitor `M_ord` (`orderMonitorDFA`) and its aperiodicity (Lemma 6.1) via
      `AperiodicDMA.scan_iter_aperiodic`
    - Pure-past formulas and `HistoryTests.Test` encodings for `λ_{r,i}`, `initRank`, `dStep`,
      `dDrop`, `posStreett`, `negStreett`, and `Ψ_r`
    - Unconditional instantiation of `AutomatonProvider n`
    - Unconditional original-language weak completeness (Theorem 1.1(2)) under standard
      memoryful CGS semantics. -/
namespace ATLstarPast.AperiodicAutomata

open Expr Calculus BooleanReasoning TemporalDerivations LinearWords LinearCompleteness CanonicalTypes
open OriginAndPastState LinearSeparation AperiodicPast AperiodicDMA
open MonitorOrder HistoryTests TruthAndOrigComplete

universe u

section Helpers
variable {n : Nat}
local notation "F" => Formula n

/-! ### 1. Congruence, Substitution, and Word-Semantics Helpers -/

theorem proves_iff_neg {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (neg a) (neg b)) :=
  fromOne h (by simp; grind)

theorem proves_iff_conj {a1 b1 a2 b2 : F}
    (h1 : Proves (iffF a1 b1)) (h2 : Proves (iffF a2 b2)) :
    Proves (iffF (conj a1 a2) (conj b1 b2)) :=
  fromTwo h1 h2 (by simp; grind)

theorem proves_iff_imp {a1 b1 a2 b2 : F}
    (h1 : Proves (iffF a1 b1)) (h2 : Proves (iffF a2 b2)) :
    Proves (iffF (imp a1 a2) (imp b1 b2)) :=
  fromTwo h1 h2 (by simp; grind)

theorem proves_iff_iff {a1 b1 a2 b2 : F}
    (h1 : Proves (iffF a1 b1)) (h2 : Proves (iffF a2 b2)) :
    Proves (iffF (iffF a1 a2) (iffF b1 b2)) :=
  fromTwo h1 h2 (by simp; grind)

theorem proves_iff_nextTime {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (nextTime a) (nextTime b)) :=
  iff_intro (mapX (iff_mp h)) (mapX (iff_mpr h))

theorem proves_iff_always {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (always a) (always b)) :=
  iff_intro (mapG (iff_mp h)) (mapG (iff_mpr h))

theorem proves_iff_eventually {a b : F} (h : Proves (iffF a b)) :
    Proves (iffF (eventually a) (eventually b)) := by
  have hEv : ∀ x : F, Proves (iffF (eventually x) (neg (always (neg x)))) := fun x => by
    have hLin : Linear (iffF (eventually (.atom 0)) (neg (always (neg (.atom 0)))) : F) :=
      linearIff (linearEventually (.atom 0)) (.neg (linearAlways (.neg (.atom 0))))
    have hVal : ∀ (w : Word) (k : Nat),
        LinearWords.holds w (iffF (eventually (.atom 0)) (neg (always (neg (.atom 0)))) : F) k := by
      intro w k
      simp only [holds_iffF, holds_eventually, holds_always, LinearWords.holds]
      constructor
      · rintro ⟨t, ht, hwt⟩ hAll; exact hAll t ht hwt
      · intro hNotAll
        exact Classical.byContradiction (fun hNo => hNotAll fun t ht hwt => hNo ⟨t, ht, hwt⟩)
    simpa [Expr.subst, iffF, imp, eventually, always, top, neg] using
      proves_subst_of_word_valid hLin hVal (fun _ => x)
  exact iff_trans (hEv a) (iff_trans (proves_iff_neg (proves_iff_always (proves_iff_neg h))) (iff_symm (hEv b)))

theorem proves_iff_orList : ∀ {xs ys : List F},
    xs.length = ys.length →
    (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), Proves (iffF xs[i] ys[i])) →
    Proves (iffF (orList xs) (orList ys))
  | [], [], _, _ => tautology _ (by simp [orList])
  | [x], [y], _, h => by
    simpa [orList] using h 0 (by simp) (by simp)
  | x :: x' :: xs, y :: y' :: ys, hLen, h => by
    have hHead : Proves (iffF x y) := h 0 (by simp) (by simp)
    have hTail : Proves (iffF (orList (x' :: xs)) (orList (y' :: ys))) :=
      proves_iff_orList (by simp only [List.length_cons] at hLen ⊢; omega) (fun i h1 h2 =>
        h (i + 1) (by simp only [List.length_cons] at h1 ⊢; omega) (by simp only [List.length_cons] at h2 ⊢; omega))
    change Proves (iffF (disj x (orList (x' :: xs))) (disj y (orList (y' :: ys))))
    exact fromTwo hHead hTail (by simp; grind)

theorem proves_iff_andList : ∀ {xs ys : List F},
    xs.length = ys.length →
    (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), Proves (iffF xs[i] ys[i])) →
    Proves (iffF (andList xs) (andList ys))
  | [], [], _, _ => tautology _ (by simp [andList])
  | x :: xs, y :: ys, hLen, h => by
    have hHead : Proves (iffF x y) := h 0 (by simp) (by simp)
    have hTail : Proves (iffF (andList xs) (andList ys)) :=
      proves_iff_andList (by simp only [List.length_cons] at hLen ⊢; omega) (fun i h1 h2 =>
        h (i + 1) (by simp only [List.length_cons] at h1 ⊢; omega) (by simp only [List.length_cons] at h2 ⊢; omega))
    exact proves_iff_conj hHead hTail

theorem subst_orList (img : Nat → F) : ∀ (fs : List F),
    (orList fs).subst img = orList (fs.map (fun f => f.subst img))
  | [] => rfl
  | [f] => rfl
  | f :: g :: rest => by
    change disj (f.subst img) ((orList (g :: rest)).subst img) =
      disj (f.subst img) (orList ((g :: rest).map (fun x => x.subst img)))
    rw [subst_orList img (g :: rest)]

theorem subst_andList (img : Nat → F) : ∀ (fs : List F),
    (andList fs).subst img = andList (fs.map (fun f => f.subst img))
  | [] => rfl
  | f :: rest => by
    change conj (f.subst img) ((andList rest).subst img) =
      conj (f.subst img) (andList (rest.map (fun x => x.subst img)))
    rw [subst_andList img rest]

theorem linear_orList : ∀ {fs : List F}, (∀ f ∈ fs, Linear f) → Linear (orList fs)
  | [], _ => .bot
  | [f], h => h f List.mem_cons_self
  | f :: g :: rest, h =>
    linearDisj (h f List.mem_cons_self)
      (linear_orList (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem linear_andList : ∀ {fs : List F}, (∀ f ∈ fs, Linear f) → Linear (andList fs)
  | [], _ => linearTop
  | f :: rest, h =>
    .conj (h f List.mem_cons_self)
      (linear_andList (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem purePast_orList : ∀ {fs : List F}, (∀ f ∈ fs, PurePast f) → PurePast (orList fs)
  | [], _ => .bot
  | [f], h => h f List.mem_cons_self
  | f :: g :: rest, h =>
    .neg (.both (.neg (h f List.mem_cons_self))
      (.neg (purePast_orList (fun x hx => h x (List.mem_cons_of_mem _ hx)))))

theorem atoms_orList {P : Nat → Prop} : ∀ {fs : List F},
    (∀ f ∈ fs, ∀ p ∈ LinearWords.atoms f, P p) →
    ∀ p ∈ LinearWords.atoms (orList fs), P p
  | [], _, _, hp => by simp [orList, LinearWords.atoms] at hp
  | [f], h, p, hp => h f List.mem_cons_self p hp
  | f :: g :: rest, h, p, hp => by
    change p ∈ LinearWords.atoms (disj f (orList (g :: rest))) at hp
    simp only [disj, LinearWords.atoms, List.mem_append] at hp
    rcases hp with hp1 | hp2
    · exact h f List.mem_cons_self p hp1
    · exact atoms_orList (fun x hx => h x (List.mem_cons_of_mem _ hx)) p hp2

theorem atoms_andList {P : Nat → Prop} : ∀ {fs : List F},
    (∀ f ∈ fs, ∀ p ∈ LinearWords.atoms f, P p) →
    ∀ p ∈ LinearWords.atoms (andList fs), P p
  | [], _, _, hp => by simp [andList, top, LinearWords.atoms] at hp
  | f :: rest, h, p, hp => by
    simp only [andList, LinearWords.atoms, List.mem_append] at hp
    rcases hp with hp1 | hp2
    · exact h f List.mem_cons_self p hp1
    · exact atoms_andList (fun x hx => h x (List.mem_cons_of_mem _ hx)) p hp2

theorem holds_orList_word (w : Word) (k : Nat) : ∀ (fs : List F),
    LinearWords.holds w (orList fs) k ↔ ∃ f ∈ fs, LinearWords.holds w f k
  | [] => by simp [orList, LinearWords.holds]
  | [f] => by simp [orList]
  | f :: g :: rest => by
    change (¬ (¬ LinearWords.holds w f k ∧ ¬ LinearWords.holds w (orList (g :: rest)) k)) ↔
      ∃ x ∈ f :: g :: rest, LinearWords.holds w x k
    rw [holds_orList_word w k (g :: rest)]
    constructor
    · intro h
      by_cases hf : LinearWords.holds w f k
      · exact ⟨f, List.mem_cons_self, hf⟩
      · have hRest : ∃ x ∈ g :: rest, LinearWords.holds w x k :=
          Classical.byContradiction (fun hno => h ⟨hf, hno⟩)
        obtain ⟨x, hx, hxw⟩ := hRest
        exact ⟨x, List.mem_cons_of_mem _ hx, hxw⟩
    · rintro ⟨x, hx, hxw⟩ ⟨hf, hnr⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hf hxw
      · exact hnr ⟨x, hx', hxw⟩

theorem holds_andList_word (w : Word) (k : Nat) : ∀ (fs : List F),
    LinearWords.holds w (andList fs) k ↔ ∀ f ∈ fs, LinearWords.holds w f k
  | [] => by simp [andList, top, LinearWords.holds]
  | f :: rest => by
    simp only [andList, LinearWords.holds, List.mem_cons, forall_eq_or_imp, holds_andList_word w k rest]

theorem future_holds_shift {f : F} (hf : PastMonitor.Future f) (w : Word) (k d : Nat) :
    LinearWords.holds w f (k + d) ↔ LinearWords.holds (fun t => w (k + t)) f d := by
  induction hf generalizing d with
  | atom p => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih d)
  | conj _ _ ia ib => exact and_congr (ia d) (ib d)
  | next _ ih =>
    simpa only [LinearWords.holds, Nat.add_assoc] using ih (d + 1)
  | untilCase _ _ ia ib =>
    simp only [LinearWords.holds]
    constructor
    · rintro ⟨j, hle, hbj, ha⟩
      refine ⟨j - k, by omega, (ib (j - k)).mp (by rwa [show k + (j - k) = j by omega]), fun i hi1 hi2 => ?_⟩
      exact (ia i).mp (ha (k + i) (by omega) (by omega))
    · rintro ⟨j, hle, hbj, ha⟩
      refine ⟨k + j, by omega, (ib j).mpr hbj, fun i hi1 hi2 => ?_⟩
      have := (ia (i - k)).mpr (ha (i - k) (by omega) (by omega))
      rwa [show k + (i - k) = i by omega] at this

theorem wordLetter_shift (m : Nat) (w : Word) (k t : Nat) :
    wordLetter m (fun u => w (k + u)) t = wordLetter m w (k + t) := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Fin.ext
    change (wordLetter m (fun u => w (k + u)) t).val + (if w (k + t) m then 1 else 0) * 2 ^ m =
      (wordLetter m w (k + t)).val + (if w (k + t) m then 1 else 0) * 2 ^ m
    rw [congrArg Fin.val ih]

theorem purePast_linear {f : F} (hp : PurePast f) : Linear f := by
  induction hp with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | both _ _ ia ib => exact .conj ia ib
  | prior _ ih => exact .previous ih
  | since _ _ ia ib => exact .since ia ib

theorem future_linear {f : F} (hf : PastMonitor.Future f) : Linear f := by
  induction hf with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib
  | next _ ih => exact .next ih
  | untilCase _ _ ia ib => exact .untilCase ia ib

end Helpers

/-! ### 2. Appendix A.3: Pure-Future Residual Formulas for an `ADPA` -/

section Residuals
variable {n : Nat}
local notation "F" => Formula n

theorem adpa_residual_formulas {m : Nat} (A : ADPA (2 ^ m)) :
    ∃ rhoPat : Fin A.dfa.numStates → F,
      (∀ i, PastMonitor.Future (rhoPat i)) ∧
      (∀ i, ∀ p ∈ LinearWords.atoms (rhoPat i), p < m) ∧
      (∀ i w k, LinearWords.holds w (rhoPat i) k ↔
        A.acceptsFrom i (fun t => wordLetter m w (k + t))) := by
  classical
  let Q := A.dfa.numStates
  -- For every `(i, j)`, get a `PurePast` formula `reach i j` for `A.dfa.runPrefix i (wordLetter m w) k = j`!
  have hReach : ∀ i j : Fin Q, ∃ f : F, PurePast f ∧
      (∀ p ∈ LinearWords.atoms f, p < m) ∧
      (∀ w k, LinearWords.holds w f k ↔ A.dfa.runPrefix i (wordLetter m w) k = j) :=
    fun i j => aperiodic_dfa_purePast m A.dfa i j
  let reach (i j : Fin Q) : F := Classical.choose (hReach i j)
  have hReachSpec : ∀ i j, PurePast (reach i j) ∧
      (∀ p ∈ LinearWords.atoms (reach i j), p < m) ∧
      (∀ w k, LinearWords.holds w (reach i j) k ↔ A.dfa.runPrefix i (wordLetter m w) k = j) :=
    fun i j => Classical.choose_spec (hReach i j)
  -- Priority formula `prioF i c`: holds at `(w, k)` iff `A.prio (runAt A.dfa i (wordLetter m w) (k + 1)) = c`!
  let prioF (i : Fin Q) (c : Nat) : F :=
    orList (((List.finRange Q).filter fun j => decide (A.prio j = c)).map fun j => reach i j)
  have hPrioLin : ∀ i c, Linear (prioF i c) := fun i c =>
    linear_orList (fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
      exact purePast_linear (hReachSpec i j).1)
  have hPrioAtoms : ∀ i c, ∀ p ∈ LinearWords.atoms (prioF i c), p < m := fun i c =>
    atoms_orList (fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
      exact (hReachSpec i j).2.1)
  have hPrioHolds : ∀ i c w k, LinearWords.holds w (prioF i c) k ↔
      A.prio (runAt A.dfa i (wordLetter m w) (k + 1)) = c := by
    intro i c w k
    rw [holds_orList_word]
    constructor
    · rintro ⟨f, hf, hfw⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
      have hPr := of_decide_eq_true (List.mem_filter.mp hj).2
      have hRun := (hReachSpec i j).2.2 w k |>.mp hfw
      rw [runAt_succ_eq_runPrefix, hRun]; exact hPr
    · intro hPr
      let j := A.dfa.runPrefix i (wordLetter m w) k
      have hjPr : A.prio j = c := by rw [runAt_succ_eq_runPrefix] at hPr; exact hPr
      refine ⟨reach i j, List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjPr⟩, rfl⟩, ?_⟩
      exact ((hReachSpec i j).2.2 w k).mpr rfl
  -- Linear parity acceptance formula `accLin i` evaluated at position `0`!
  let accLin (i : Fin Q) : F :=
    orList (((List.range A.prioBound).filter fun c => decide (c % 2 = 0)).map fun c =>
      conj (always (eventually (prioF i c)))
           (andList ((List.range c).map fun c' => eventually (always (neg (prioF i c'))))))
  have hAccLin : ∀ i, Linear (accLin i) := fun i =>
    linear_orList (fun f hf => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
      refine .conj (linearAlways (linearEventually (hPrioLin i c))) ?_
      exact linear_andList (fun g hg => by
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hg
        exact linearEventually (linearAlways (.neg (hPrioLin i c')))))
  have hAccAtoms : ∀ i, ∀ p ∈ LinearWords.atoms (accLin i), p < m := fun i =>
    atoms_orList (fun f hf => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
      intro p hp
      simp only [LinearWords.atoms, List.mem_append, always, eventually, top, List.not_mem_nil, false_or] at hp
      rcases hp with hp1 | hp2
      · exact hPrioAtoms i c p hp1
      · exact atoms_andList (fun g hg => by
          obtain ⟨c', _, rfl⟩ := List.mem_map.mp hg
          intro p' hp'
          simp only [LinearWords.atoms, List.mem_append, always, eventually, top, List.not_mem_nil, false_or] at hp'
          exact hPrioAtoms i c' p' hp') p hp2)
  have hAccHolds : ∀ i w, LinearWords.holds w (accLin i) 0 ↔ A.acceptsFrom i (wordLetter m w) := by
    intro i w
    rw [holds_orList_word]
    unfold ADPA.acceptsFrom
    constructor
    · rintro ⟨f, hf, hfw⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
      obtain ⟨hcLt, hcEven⟩ := List.mem_filter.mp hc
      refine ⟨c, List.mem_range.mp hcLt, of_decide_eq_true hcEven, ?_, ?_⟩
      · intro N
        have hGF := (holds_always ..).mp hfw.1 N (Nat.zero_le _)
        obtain ⟨t, ht, hPt⟩ := (holds_eventually ..).mp hGF
        exact ⟨t + 1, by omega, (hPrioHolds i c w t).mp hPt⟩
      · intro c' hc'
        have hAll := (holds_andList_word w 0 _).mp hfw.2
        have hFG := hAll _ (List.mem_map.mpr ⟨c', List.mem_range.mpr hc', rfl⟩)
        obtain ⟨N, _, hG⟩ := (holds_eventually ..).mp hFG
        refine ⟨N + 1, fun t ht hEq => ?_⟩
        have hNeg := (holds_always ..).mp hG (t - 1) (by omega)
        apply hNeg
        exact (hPrioHolds i c' w (t - 1)).mpr (by rwa [show t - 1 + 1 = t by omega])
    · rintro ⟨c, hcLt, hcEven, hInf, hNoSmall⟩
      refine ⟨_, List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hcLt, decide_eq_true hcEven⟩, rfl⟩, ?_, ?_⟩
      · rw [holds_always]
        intro N _
        rw [holds_eventually]
        obtain ⟨t, ht, hEq⟩ := hInf (N + 1)
        exact ⟨t - 1, by omega, (hPrioHolds i c w (t - 1)).mpr (by rwa [show t - 1 + 1 = t by omega])⟩
      · rw [holds_andList_word]
        intro g hg
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hg
        obtain ⟨N, hN⟩ := hNoSmall c' (List.mem_range.mp hc')
        rw [holds_eventually]
        refine ⟨N, Nat.zero_le _, ?_⟩
        rw [holds_always]
        intro t ht hPt
        exact hN (t + 1) (by omega) ((hPrioHolds i c' w t).mp hPt)
  -- Separate each `accLin i` at position `0` into a pure-future formula `rhoPat i`!
  have hSep : ∀ i : Fin Q, ∃ f0 : F, PastMonitor.Future f0 ∧
      (∀ p ∈ LinearWords.atoms f0, p < m) ∧
      (∀ w, LinearWords.holds w f0 0 ↔ A.acceptsFrom i (wordLetter m w)) := by
    intro i
    obtain ⟨f0, hf0, hf0Atoms, hf0Eq⟩ := pureFutureAtZero (hAccLin i)
    exact ⟨f0, hf0, fun p hp => hAccAtoms i p (hf0Atoms p hp), fun w => (hf0Eq w).symm.trans (hAccHolds i w)⟩
  refine ⟨fun i => Classical.choose (hSep i),
    fun i => (Classical.choose_spec (hSep i)).1,
    fun i => (Classical.choose_spec (hSep i)).2.1,
    fun i w k => ?_⟩
  have hSpec := Classical.choose_spec (hSep i)
  have hSh := future_holds_shift hSpec.1 w k 0
  simp only [Nat.add_zero] at hSh
  rw [hSh, hSpec.2.2 (fun t => w (k + t))]
  have hWL : wordLetter m (fun t => w (k + t)) = fun t => wordLetter m w (k + t) := by
    funext t; exact wordLetter_shift m w k t
  rw [hWL]

end Residuals

/-! ### 3. Section 6.1 (Lemma 6.1): Aperiodic Order Monitor `orderMonitorDFA` -/

section OrderMonitor

private def ordStep {m : Nat} (D : AperiodicDFA m) (perm : List (Fin D.numStates)) (a : Fin m) :
    List (Fin D.numStates) :=
  nextOrder (fun q => D.step q a) perm (List.finRange D.numStates)

private theorem ordStep_perm {m : Nat} (D : AperiodicDFA m) (perm : List (Fin D.numStates)) (a : Fin m) :
    (ordStep D perm a).length = D.numStates ∧ (ordStep D perm a).Nodup := by
  have hNd : (ordStep D perm a).Nodup := scan_nodup [] _ List.nodup_nil
  have hLe : (ordStep D perm a).length ≤ D.numStates := by
    have := nodup_length_le_of_subset hNd (fun x _ => List.mem_finRange x)
    simpa [List.length_finRange] using this
  have hGe : D.numStates ≤ (ordStep D perm a).length := by
    have := nodup_length_le_of_subset (List.nodup_finRange D.numStates)
      (fun x hx => nextOrder_contains (fun q => D.step q a) perm (List.finRange D.numStates) hx)
    simpa only [List.length_finRange, ordStep] using this
  exact ⟨by omega, hNd⟩

private def ordSpawn {m : Nat} (D : AperiodicDFA m) :
    List (Fin m) → List (Fin D.numStates)
  | [] => []
  | _ :: r => (List.finRange D.numStates).map (fun q => r.foldl D.step q) ++ ordSpawn D r

private theorem foldl_ordStep {m : Nat} (D : AperiodicDFA m) :
    ∀ (u : List (Fin m)) (perm : List (Fin D.numStates)),
      perm.Nodup →
      u.foldl (ordStep D) perm =
        scan [] (perm.map (fun q => u.foldl D.step q) ++ ordSpawn D u) := by
  intro u
  induction u with
  | nil =>
    intro perm hNd
    simp only [List.foldl_nil, ordSpawn, List.append_nil]
    have hId : perm.map (fun q => q) = perm := List.map_id perm
    rw [hId]
    exact (scan_eq_self_of_nodup [] perm hNd (fun _ _ h => by cases h)).symm
  | cons a r ih =>
    intro perm _
    simp only [List.foldl_cons, ordSpawn]
    rw [ih (ordStep D perm a) (ordStep_perm D perm a).2]
    unfold ordStep nextOrder
    rw [scan_map_comm, List.map_append, List.append_assoc]
    congr 2
    rw [List.map_map]
    apply List.map_congr_left
    intro q _; rfl

/-- Order monitor `M_ord` (Section 6.1, Lemma 6.1) as an `AperiodicDFA m` on `allPerms D.numStates`. -/
def orderMonitorDFA {m : Nat} (D : AperiodicDFA m) : AperiodicDFA m :=
  let Q := D.numStates
  let Perms := allPerms Q
  let stepFn (p : Fin Perms.length) (a : Fin m) : Fin Perms.length :=
    listIdxOf Perms (ordStep D Perms[p.val] a) ((mem_allPerms Q _).mpr (ordStep_perm D _ a))
  { numStates := Perms.length
    numStates_pos := allPerms_pos Q
    step := stepFn
    aperiodic := by
      obtain ⟨N, hApD⟩ := D.aperiodic
      have hStepVal : ∀ p a, Perms[(stepFn p a).val] = ordStep D Perms[p.val] a := fun p a =>
        listIdxOf_getElem Perms _ _
      have hFoldVal : ∀ (u : List (Fin m)) (p : Fin Perms.length),
          Perms[(u.foldl stepFn p).val] = u.foldl (ordStep D) Perms[p.val] := by
        intro u
        induction u with
        | nil => intro _; rfl
        | cons a r ih =>
          intro p
          simp only [List.foldl_cons, ih, hStepVal]
      have hPermsNd : Perms.Nodup := allPerms_nodup Q
      refine ⟨N + 1, fun u hu p => ?_⟩
      -- Show `Perms[(iter runU (N + 3) p).val] = Perms[(iter runU (N + 2) p).val]` via `scan_iter_aperiodic`!
      let runU (x : Fin Perms.length) := u.foldl stepFn x
      let g (q : Fin Q) := u.foldl D.step q
      let B := ordSpawn D u
      let stepL (L : List (Fin Q)) := scan [] (L.map g ++ B)
      have hIterVal : ∀ k, Perms[(iter runU k p).val] = iter stepL k Perms[p.val] := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change Perms[(u.foldl stepFn (iter runU k p)).val] = stepL (iter stepL k Perms[p.val])
          rw [hFoldVal, ← ih]
          have hNdK : Perms[(iter runU k p).val].Nodup :=
            ((mem_allPerms Q _).mp (List.getElem_mem (iter runU k p).isLt)).2
          exact foldl_ordStep D u _ hNdK
      have hListEq : Perms[(iter runU (N + 3) p).val] = Perms[(iter runU (N + 2) p).val] := by
        rw [hIterVal (N + 3), hIterVal (N + 2)]
        exact scan_iter_aperiodic g B N (hApD u hu) Perms[p.val]
      have h1 := listIdxOf_eq_of_getElem hPermsNd (iter runU (N + 3) p).isLt
        (List.getElem_mem (iter runU (N + 3) p).isLt) rfl
      have h2 := listIdxOf_eq_of_getElem hPermsNd (iter runU (N + 2) p).isLt
        (List.getElem_mem (iter runU (N + 3) p).isLt) hListEq.symm
      exact Fin.ext (h1.symm.trans h2) }

/-- Sequence of state permutations maintained by the order monitor BEFORE reading `w k`:
    `ordSeq D w 0 = List.finRange D.numStates`,
    `ordSeq D w (k + 1) = ordStep D (ordSeq D w k) (w k)`. -/
def ordSeq {m : Nat} (D : AperiodicDFA m) (w : Nat → Fin m) : Nat → List (Fin D.numStates)
  | 0 => List.finRange D.numStates
  | k + 1 => ordStep D (ordSeq D w k) (w k)

theorem ordSeq_perm {m : Nat} (D : AperiodicDFA m) (w : Nat → Fin m) (k : Nat) :
    (ordSeq D w k).length = D.numStates ∧ (ordSeq D w k).Nodup := by
  cases k with
  | zero => exact ⟨List.length_finRange, List.nodup_finRange _⟩
  | succ k => exact ordStep_perm D (ordSeq D w k) (w k)

theorem ordSeq_eq_runPrefix {m : Nat} (D : AperiodicDFA m) (w : Nat → Fin m) :
    let Perms := allPerms D.numStates
    let p0 : Fin (orderMonitorDFA D).numStates :=
      listIdxOf Perms (List.finRange D.numStates)
        ((mem_allPerms D.numStates _).mpr ⟨List.length_finRange, List.nodup_finRange _⟩)
    ∀ k, Perms[((orderMonitorDFA D).runPrefix p0 w k).val]'((orderMonitorDFA D).runPrefix p0 w k).isLt = ordSeq D w (k + 1) := by
  intro Perms p0 k
  induction k with
  | zero =>
    change Perms[(listIdxOf Perms (ordStep D (Perms[p0.val]'p0.isLt) (w 0)) _).val] = ordStep D (List.finRange D.numStates) (w 0)
    rw [listIdxOf_getElem]
    have hp0 : Perms[p0.val]'p0.isLt = List.finRange D.numStates := listIdxOf_getElem Perms _ _
    rw [hp0]
  | succ k ih =>
    change Perms[(listIdxOf Perms (ordStep D (Perms[((orderMonitorDFA D).runPrefix p0 w k).val]'((orderMonitorDFA D).runPrefix p0 w k).isLt) (w (k + 1))) _).val] =
      ordStep D (ordSeq D w (k + 1)) (w (k + 1))
    rw [listIdxOf_getElem, ih]

end OrderMonitor

/-! ### 4. Constructing `AutomatonPackage n T` and `defaultAutomatonProvider` -/

section PackageConstruction
variable {n : Nat}
local notation "F" => Formula n

/-- Min-parity acceptance ↔ Streett condition on odd priorities (positive) / even priorities (negative). -/
private theorem parity_iff_posStreett (prioBound : Nat) (seq : Nat → Nat)
    (hBound : ∀ t, seq t < prioBound) :
    (∃ c < prioBound, c % 2 = 0 ∧
      (∀ N, ∃ t, N ≤ t ∧ seq t = c) ∧
      (∀ c' < c, ∃ N, ∀ t, N ≤ t → seq t ≠ c')) ↔
    (∀ c < prioBound, c % 2 = 1 →
      (∀ N, ∃ t, N ≤ t ∧ seq t = c) →
      ∃ c' < c, c' % 2 = 0 ∧ ∀ N, ∃ t, N ≤ t ∧ seq t = c') := by
  -- Helper: there is ALWAYS a least priority `cMin < prioBound` occurring infinitely often!
  have hExMin : ∃ cMin < prioBound, (∀ N, ∃ t, N ≤ t ∧ seq t = cMin) ∧
      ∀ c' < cMin, ∃ N, ∀ t, N ≤ t → seq t ≠ c' := by
    have hPrioPos : 0 < prioBound := Nat.lt_of_le_of_lt (Nat.zero_le _) (hBound 0)
    let fSeq : Nat → Fin prioBound := fun t => ⟨seq t, hBound t⟩
    obtain ⟨c0, hc0Inf⟩ := infSet_nonempty fSeq
    have hInf0 : ∀ N, ∃ t, N ≤ t ∧ seq t = c0.val := fun N => by
      obtain ⟨t, ht, hEq⟩ := (infSet_iff fSeq c0).mp hc0Inf N
      exact ⟨t, ht, congrArg Fin.val hEq⟩
    have hGen : ∀ k, k < prioBound → (∀ N, ∃ t, N ≤ t ∧ seq t = k) →
        ∃ cMin < prioBound, (∀ N, ∃ t, N ≤ t ∧ seq t = cMin) ∧
          ∀ c' < cMin, ¬ ∀ N, ∃ t, N ≤ t ∧ seq t = c' := by
      intro k
      induction k using Nat.strongRecOn with
      | ind m ih =>
        intro hm hInfM
        by_cases hSm : ∃ c', c' < m ∧ ∀ N, ∃ t, N ≤ t ∧ seq t = c'
        · obtain ⟨c', hc', hInf'⟩ := hSm
          exact ih c' hc' (by omega) hInf'
        · exact ⟨m, hm, hInfM, fun c' hc' hInf' => hSm ⟨c', hc', hInf'⟩⟩
    obtain ⟨cMin, hcMinLt, hcMinInf, hcMinLeast⟩ := hGen c0.val c0.isLt hInf0
    refine ⟨cMin, hcMinLt, hcMinInf, fun c' hc' => ?_⟩
    exact Classical.byContradiction (fun hno => hcMinLeast c' hc' fun N =>
      Classical.byContradiction (fun hno2 => hno ⟨N, fun t ht hEq => hno2 ⟨t, ht, hEq⟩⟩))
  obtain ⟨cMin, hcMinLt, hcMinInf, hcMinSmall⟩ := hExMin
  constructor
  · rintro ⟨c, hcLt, hcEven, hcInf, hcSmall⟩ cOdd _ _ hOddInf
    -- Must have `c < cOdd` (since `c` is even, `cOdd` is odd, and no `< c` occurs infinitely often)
    have hLe : c ≤ cOdd := Classical.byContradiction (fun hlt => by
      obtain ⟨N, hN⟩ := hcSmall cOdd (by omega)
      obtain ⟨t, ht, hEq⟩ := hOddInf N
      exact hN t ht hEq)
    have hLt : c < cOdd := by omega
    exact ⟨c, hLt, hcEven, hcInf⟩
  · intro hStreett
    by_cases hEven : cMin % 2 = 0
    · exact ⟨cMin, hcMinLt, hEven, hcMinInf, hcMinSmall⟩
    · exfalso
      have hOdd : cMin % 2 = 1 := by omega
      obtain ⟨c', hc', _, hc'Inf⟩ := hStreett cMin hcMinLt hOdd hcMinInf
      obtain ⟨N, hN⟩ := hcMinSmall c' hc'
      obtain ⟨t, ht, hEq⟩ := hc'Inf N
      exact hN t ht hEq

private theorem not_parity_iff_negStreett (prioBound : Nat) (seq : Nat → Nat)
    (hBound : ∀ t, seq t < prioBound) :
    (¬ ∃ c < prioBound, c % 2 = 0 ∧
      (∀ N, ∃ t, N ≤ t ∧ seq t = c) ∧
      (∀ c' < c, ∃ N, ∀ t, N ≤ t → seq t ≠ c')) ↔
    (∀ c < prioBound, c % 2 = 0 →
      (∀ N, ∃ t, N ≤ t ∧ seq t = c) →
      ∃ c' < c, c' % 2 = 1 ∧ ∀ N, ∃ t, N ≤ t ∧ seq t = c') := by
  have hExMin : ∃ cMin < prioBound, (∀ N, ∃ t, N ≤ t ∧ seq t = cMin) ∧
      ∀ c' < cMin, ∃ N, ∀ t, N ≤ t → seq t ≠ c' := by
    let fSeq : Nat → Fin prioBound := fun t => ⟨seq t, hBound t⟩
    obtain ⟨c0, hc0Inf⟩ := infSet_nonempty fSeq
    have hInf0 : ∀ N, ∃ t, N ≤ t ∧ seq t = c0.val := fun N => by
      obtain ⟨t, ht, hEq⟩ := (infSet_iff fSeq c0).mp hc0Inf N
      exact ⟨t, ht, congrArg Fin.val hEq⟩
    have hGen : ∀ k, k < prioBound → (∀ N, ∃ t, N ≤ t ∧ seq t = k) →
        ∃ cMin < prioBound, (∀ N, ∃ t, N ≤ t ∧ seq t = cMin) ∧
          ∀ c' < cMin, ¬ ∀ N, ∃ t, N ≤ t ∧ seq t = c' := by
      intro k
      induction k using Nat.strongRecOn with
      | ind m ih =>
        intro hm hInfM
        by_cases hSm : ∃ c', c' < m ∧ ∀ N, ∃ t, N ≤ t ∧ seq t = c'
        · obtain ⟨c', hc', hInf'⟩ := hSm
          exact ih c' hc' (by omega) hInf'
        · exact ⟨m, hm, hInfM, fun c' hc' hInf' => hSm ⟨c', hc', hInf'⟩⟩
    obtain ⟨cMin, hcMinLt, hcMinInf, hcMinLeast⟩ := hGen c0.val c0.isLt hInf0
    refine ⟨cMin, hcMinLt, hcMinInf, fun c' hc' => ?_⟩
    exact Classical.byContradiction (fun hno => hcMinLeast c' hc' fun N =>
      Classical.byContradiction (fun hno2 => hno ⟨N, fun t ht hEq => hno2 ⟨t, ht, hEq⟩⟩))
  obtain ⟨cMin, hcMinLt, hcMinInf, hcMinSmall⟩ := hExMin
  constructor
  · intro hNotAcc cEven _ hcEven hEvenInf
    have hMinOdd : cMin % 2 = 1 := by
      by_cases hE : cMin % 2 = 0
      · exact (hNotAcc ⟨cMin, hcMinLt, hE, hcMinInf, hcMinSmall⟩).elim
      · omega
    have hLe : cMin ≤ cEven := Classical.byContradiction (fun hlt => by
      obtain ⟨N, hN⟩ := hcMinSmall cEven (by omega)
      obtain ⟨t, ht, hEq⟩ := hEvenInf N
      exact hN t ht hEq)
    have hLt : cMin < cEven := by omega
    exact ⟨cMin, hLt, hMinOdd, hcMinInf⟩
  · intro hStreett hAcc
    obtain ⟨c, hcLt, hcEven, hcInf, hcSmall⟩ := hAcc
    obtain ⟨c', hc', _, hc'Inf⟩ := hStreett c hcLt hcEven hcInf
    obtain ⟨N, hN⟩ := hcSmall c' hc'
    obtain ⟨t, ht, hEq⟩ := hc'Inf N
    exact hN t ht hEq

/-- Precomputed pure-past order-monitor patterns and pure-future residuals for an `ADPA (2^m)`.
    Kept as a separate structure so `buildAutomatonPackage` never unfolds `orderMonitorDFA`. -/
private structure OrdPatterns (n m : Nat) (A : ADPA (2 ^ m)) where
  rhoPat : Fin A.dfa.numStates → Formula n
  rhoPat_fut : ∀ i, PastMonitor.Future (rhoPat i)
  rhoPat_holds : ∀ i w k, LinearWords.holds w (rhoPat i) k ↔
    A.acceptsFrom i (fun t => wordLetter m w (k + t))
  lamPat : Fin A.dfa.numStates → Fin A.dfa.numStates → Formula n
  lamPat_pp : ∀ r i, PurePast (lamPat r i)
  lamPat_atoms : ∀ r i, ∀ q ∈ LinearWords.atoms (lamPat r i), q < m
  lamPat_holds : ∀ r i w k, LinearWords.holds w (lamPat r i) k ↔
    (ordSeq A.dfa (wordLetter m w) k)[r.val]'(by rw [(ordSeq_perm A.dfa _ k).1]; exact r.isLt) = i
  dStepPat : Fin A.dfa.numStates → Fin A.dfa.numStates → Formula n
  dStepPat_pp : ∀ r s, PurePast (dStepPat r s)
  dStepPat_atoms : ∀ r s, ∀ q ∈ LinearWords.atoms (dStepPat r s), q < m
  dStepPat_holds : ∀ r s w k, LinearWords.holds w (dStepPat r s) k ↔
    (ordSeq A.dfa (wordLetter m w) (k + 1))[s.val]'(by rw [(ordSeq_perm A.dfa _ (k + 1)).1]; exact s.isLt) =
      A.dfa.step ((ordSeq A.dfa (wordLetter m w) k)[r.val]'(by rw [(ordSeq_perm A.dfa _ k).1]; exact r.isLt)) (wordLetter m w k)

private noncomputable def buildOrdPatterns (n m : Nat) (A : ADPA (2 ^ m)) : OrdPatterns n m A := by
  classical
  let Q := A.dfa.numStates
  have hExRho := adpa_residual_formulas (n := n) A
  let rhoPat : Fin Q → Formula n := Classical.choose hExRho
  have hRhoSpec := Classical.choose_spec hExRho
  let D_ord : AperiodicDFA (2 ^ m) := orderMonitorDFA A.dfa
  let Perms := allPerms Q
  have hPermsNd : Perms.Nodup := allPerms_nodup Q
  have hDOrdNum : D_ord.numStates = Perms.length := rfl
  let permOf (p : Fin D_ord.numStates) : List (Fin Q) := Perms[p.val]'(hDOrdNum ▸ p.isLt)
  let p0 : Fin D_ord.numStates :=
    listIdxOf Perms (List.finRange Q) ((mem_allPerms Q _).mpr ⟨List.length_finRange, List.nodup_finRange Q⟩)
  have hp0Val : permOf p0 = List.finRange Q := listIdxOf_getElem Perms _ _
  have hExOrd : ∀ p : Fin D_ord.numStates, ∃ f : Formula n, PurePast f ∧
      (∀ q ∈ LinearWords.atoms f, q < m) ∧
      (∀ w k, LinearWords.holds w f k ↔ D_ord.runPrefix p0 (wordLetter m w) k = p) :=
    fun p => aperiodic_dfa_purePast m D_ord p0 p
  let ordAfter (p : Fin D_ord.numStates) : Formula n := Classical.choose (hExOrd p)
  have hOrdAfterSpec : ∀ p, PurePast (ordAfter p) ∧
      (∀ q ∈ LinearWords.atoms (ordAfter p), q < m) ∧
      (∀ w k, LinearWords.holds w (ordAfter p) k ↔ D_ord.runPrefix p0 (wordLetter m w) k = p) :=
    fun p => Classical.choose_spec (hExOrd p)
  let ordBefore (p : Fin D_ord.numStates) : Formula n :=
    if p = p0 then disj (neg (previous top)) (previous (ordAfter p0))
    else previous (ordAfter p)
  have hOrdBeforePP : ∀ p, PurePast (ordBefore p) := fun p => by
    unfold ordBefore
    split
    · exact .neg (.both (.neg (.neg (.prior (.neg .bot)))) (.neg (.prior (hOrdAfterSpec p0).1)))
    · exact .prior (hOrdAfterSpec p).1
  have hOrdBeforeAtoms : ∀ p, ∀ q ∈ LinearWords.atoms (ordBefore p), q < m := fun p q hq => by
    unfold ordBefore at hq
    split at hq
    · simp only [disj, top, LinearWords.atoms, List.mem_append, List.not_mem_nil, false_or] at hq
      exact (hOrdAfterSpec p0).2.1 q hq
    · exact (hOrdAfterSpec p).2.1 q hq
  have hOrdBeforeHolds : ∀ p w k, LinearWords.holds w (ordBefore p) k ↔
      ordSeq A.dfa (wordLetter m w) k = permOf p := by
    intro p w k
    have hEqIdx : ∀ k', D_ord.runPrefix p0 (wordLetter m w) k' = p ↔
        ordSeq A.dfa (wordLetter m w) (k' + 1) = permOf p := by
      intro k'
      have hRun : permOf (D_ord.runPrefix p0 (wordLetter m w) k') = ordSeq A.dfa (wordLetter m w) (k' + 1) :=
        ordSeq_eq_runPrefix A.dfa (wordLetter m w) k'
      constructor
      · intro h; rw [← hRun, h]
      · intro h
        have hRunLt : (D_ord.runPrefix p0 (wordLetter m w) k').val < Perms.length :=
          (D_ord.runPrefix p0 (wordLetter m w) k').isLt
        have hpLt : p.val < Perms.length := p.isLt
        have hEqL : Perms[(D_ord.runPrefix p0 (wordLetter m w) k').val]'hRunLt = Perms[p.val]'hpLt := hRun.trans h
        have h1 := listIdxOf_eq_of_getElem hPermsNd hRunLt (List.getElem_mem hpLt) hEqL
        have h2 := listIdxOf_eq_of_getElem hPermsNd hpLt (List.getElem_mem hpLt) rfl
        exact Fin.ext (h1.symm.trans h2)
    cases k with
    | zero =>
      unfold ordBefore
      split
      · rename_i hpEq; subst hpEq
        simp only [disj, top, LinearWords.holds, Nat.not_lt_zero, false_and, not_false_eq_true,
          not_true_eq_false, false_and, true_iff, ordSeq, hp0Val]
        rfl
      · rename_i hpNe
        simp only [LinearWords.holds, Nat.not_lt_zero, false_and, false_iff, ordSeq]
        intro hEq
        apply hpNe
        have hpLt : p.val < Perms.length := p.isLt
        have hp0Lt : p0.val < Perms.length := p0.isLt
        have h1 := listIdxOf_eq_of_getElem hPermsNd hpLt (List.getElem_mem hp0Lt) (hEq.symm.trans hp0Val.symm)
        have h2 := listIdxOf_eq_of_getElem hPermsNd hp0Lt (List.getElem_mem hp0Lt) rfl
        exact Fin.ext (h1.symm.trans h2)
    | succ k' =>
      unfold ordBefore
      split
      · rename_i hpEq; subst hpEq
        have hAft := (hOrdAfterSpec p0).2.2 w k'
        have hDisj : LinearWords.holds w (disj (neg (previous top)) (previous (ordAfter p0))) (k' + 1) ↔
            LinearWords.holds w (ordAfter p0) k' := by
          simp [disj, top, LinearWords.holds]
        exact hDisj.trans (hAft.trans (hEqIdx k'))
      · simp only [LinearWords.holds, Nat.zero_lt_succ, Nat.add_sub_cancel, true_and]
        exact ((hOrdAfterSpec p).2.2 w k').trans (hEqIdx k')
  let permAt (p : Fin D_ord.numStates) (r : Fin Q) : Fin Q :=
    (permOf p)[r.val]'(by rw [((mem_allPerms Q _).mp (List.getElem_mem (hDOrdNum ▸ p.isLt))).1]; exact r.isLt)
  let ordAt (w : Word) (k : Nat) (r : Fin Q) : Fin Q :=
    (ordSeq A.dfa (wordLetter m w) k)[r.val]'(by rw [(ordSeq_perm A.dfa _ k).1]; exact r.isLt)
  let lamPat (r i : Fin Q) : Formula n :=
    orList (((List.finRange D_ord.numStates).filter fun p => decide (permAt p r = i)).map ordBefore)
  have hLamPP : ∀ r i, PurePast (lamPat r i) := fun r i =>
    purePast_orList (fun f hf => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf; exact hOrdBeforePP p)
  have hLamAtoms : ∀ r i, ∀ q ∈ LinearWords.atoms (lamPat r i), q < m := fun r i =>
    atoms_orList (fun f hf => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hf; exact hOrdBeforeAtoms p)
  have hLamHolds : ∀ r i w k, LinearWords.holds w (lamPat r i) k ↔ ordAt w k r = i := by
    intro r i w k
    rw [holds_orList_word]
    constructor
    · rintro ⟨f, hf, hfw⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      have hEqP := (hOrdBeforeHolds p w k).mp hfw
      have hAt : permAt p r = i := of_decide_eq_true (List.mem_filter.mp hp).2
      simp only [ordAt, hEqP]; exact hAt
    · intro hAt
      have hMem : ordSeq A.dfa (wordLetter m w) k ∈ Perms :=
        (mem_allPerms Q _).mpr (ordSeq_perm A.dfa _ k)
      let p : Fin D_ord.numStates := listIdxOf Perms (ordSeq A.dfa (wordLetter m w) k) hMem
      have hpEq : permOf p = ordSeq A.dfa (wordLetter m w) k := listIdxOf_getElem Perms _ _
      have hpAt : permAt p r = i := by simp only [permAt, hpEq]; exact hAt
      refine ⟨ordBefore p, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true hpAt⟩, rfl⟩, ?_⟩
      exact (hOrdBeforeHolds p w k).mpr hpEq.symm
  let dStepCond (r s : Fin Q) (p : Fin D_ord.numStates) (c : Fin (2 ^ m)) : Bool :=
    decide ((ordStep A.dfa (permOf p) c)[s.val]'(by rw [(ordStep_perm A.dfa _ c).1]; exact s.isLt) =
            A.dfa.step (permAt p r) c)
  let dStepPat (r s : Fin Q) : Formula n :=
    orList ((List.finRange D_ord.numStates).flatMap fun p =>
      ((List.finRange (2 ^ m)).filter fun c => dStepCond r s p c).map fun c =>
        conj (ordBefore p) (letterFormula m c))
  have hDStepPP : ∀ r s, PurePast (dStepPat r s) := fun r s =>
    purePast_orList (fun f hf => by
      obtain ⟨p, _, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
      exact .both (hOrdBeforePP p) (letterFormula_purePast m c))
  have hDStepAtoms : ∀ r s, ∀ q ∈ LinearWords.atoms (dStepPat r s), q < m := fun r s =>
    atoms_orList (fun f hf => by
      obtain ⟨p, _, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
      intro q hq
      simp only [LinearWords.atoms, List.mem_append] at hq
      exact hq.elim (hOrdBeforeAtoms p q) (letterFormula_atoms m c q))
  have hDStepHolds : ∀ r s w k, LinearWords.holds w (dStepPat r s) k ↔
      ordAt w (k + 1) s = A.dfa.step (ordAt w k r) (wordLetter m w k) := by
    intro r s w k
    rw [holds_orList_word]
    constructor
    · rintro ⟨f, hf, hfw⟩
      obtain ⟨p, _, hm⟩ := List.mem_flatMap.mp hf
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      have hCond := of_decide_eq_true (List.mem_filter.mp hc).2
      have hP := (hOrdBeforeHolds p w k).mp hfw.1
      have hC := (letterFormula_holds m c w k).mp hfw.2
      have hNext : ordSeq A.dfa (wordLetter m w) (k + 1) = ordStep A.dfa (permOf p) c := by
        simp only [ordSeq, hP, hC]
      simp only [ordAt, hNext, hP, hC]; exact hCond
    · intro hEq
      have hMem : ordSeq A.dfa (wordLetter m w) k ∈ Perms :=
        (mem_allPerms Q _).mpr (ordSeq_perm A.dfa _ k)
      let p : Fin D_ord.numStates := listIdxOf Perms (ordSeq A.dfa (wordLetter m w) k) hMem
      have hpEq : permOf p = ordSeq A.dfa (wordLetter m w) k := listIdxOf_getElem Perms _ _
      let c : Fin (2 ^ m) := wordLetter m w k
      have hCond : dStepCond r s p c = true := by
        unfold dStepCond
        apply decide_eq_true
        have hNext : ordStep A.dfa (permOf p) c = ordSeq A.dfa (wordLetter m w) (k + 1) := by
          simp only [ordSeq, hpEq, c]
        have hPAt : permAt p r = ordAt w k r := by simp only [permAt, ordAt, hpEq]
        simp only [hNext, hPAt]; exact hEq
      refine ⟨conj (ordBefore p) (letterFormula m c),
        List.mem_flatMap.mpr ⟨p, List.mem_finRange p,
          List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, hCond⟩, rfl⟩⟩,
        (hOrdBeforeHolds p w k).mpr hpEq.symm, (letterFormula_holds m c w k).mpr rfl⟩
  exact
    { rhoPat := rhoPat
      rhoPat_fut := hRhoSpec.1
      rhoPat_holds := hRhoSpec.2.2
      lamPat := lamPat
      lamPat_pp := hLamPP
      lamPat_atoms := hLamAtoms
      lamPat_holds := hLamHolds
      dStepPat := dStepPat
      dStepPat_pp := hDStepPP
      dStepPat_atoms := hDStepAtoms
      dStepPat_holds := hDStepHolds }

private noncomputable def buildAutomatonPackageOf (T : LinearFutureTarget n)
    (A : ADPA (2 ^ T.inputs.length))
    (hAAcc : ∀ w : Word, A.accepts (wordLetter T.inputs.length w) ↔ LinearWords.holds w T.pattern 0)
    (P : OrdPatterns n T.inputs.length A) : AutomatonPackage n T := by
  classical
  let m := T.inputs.length
  let a0 : Formula.State n := T.inputs.head T.inputs_nonempty
  have ha0 : a0 ∈ T.inputs := List.head_mem T.inputs_nonempty
  let img : Nat → F := fun i => (T.inputs.getD i ⟨.bot, rfl⟩).val
  let Q := A.dfa.numStates
  have hQ : 0 < Q := A.dfa.numStates_pos
  let rhoPat := P.rhoPat
  have hRhoLin : ∀ i, Linear (rhoPat i) := fun i => future_linear (P.rhoPat_fut i)
  have hRhoHolds := P.rhoPat_holds
  let lamPat := P.lamPat
  have hLamPP := P.lamPat_pp
  have hLamAtoms := P.lamPat_atoms
  have hLamHolds := P.lamPat_holds
  let dStepPat := P.dStepPat
  have hDStepPP := P.dStepPat_pp
  have hDStepAtoms := P.dStepPat_atoms
  have hDStepHolds := P.dStepPat_holds
  let ordAt (w : Word) (k : Nat) (r : Fin Q) : Fin Q :=
    (ordSeq A.dfa (wordLetter m w) k)[r.val]'(by rw [(ordSeq_perm A.dfa _ k).1]; exact r.isLt)
  let initRankPat (r : Fin Q) : F := lamPat r A.q0
  let dDropPat (r : Fin Q) : F :=
    orList (((List.finRange Q).filter fun s => decide (s.val < r.val)).map fun s => dStepPat r s)
  have hDDropPP : ∀ r, PurePast (dDropPat r) := fun r =>
    purePast_orList (fun f hf => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact hDStepPP r s)
  have hDDropAtoms : ∀ r, ∀ q ∈ LinearWords.atoms (dDropPat r), q < m := fun r =>
    atoms_orList (fun f hf => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact hDStepAtoms r s)
  -- 8. Pure-past priority-at-rank formula `prioAtRankPat r c`!
  let prioAtRankPat (r : Fin Q) (c : Nat) : F :=
    orList (((List.finRange Q).filter fun i => decide (A.prio i = c)).map fun i => lamPat r i)
  have hPrioRankPP : ∀ r c, PurePast (prioAtRankPat r c) := fun r c =>
    purePast_orList (fun f hf => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; exact hLamPP r i)
  have hPrioRankAtoms : ∀ r c, ∀ q ∈ LinearWords.atoms (prioAtRankPat r c), q < m := fun r c =>
    atoms_orList (fun f hf => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf; exact hLamAtoms r i)
  have hPrioRankHolds : ∀ r c w k, LinearWords.holds w (prioAtRankPat r c) k ↔
      A.prio (ordAt w k r) = c := by
    intro r c w k
    rw [holds_orList_word]
    constructor
    · rintro ⟨f, hf, hfw⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
      have hPr := of_decide_eq_true (List.mem_filter.mp hi).2
      have hEq := (hLamHolds r i w k).mp hfw
      change ordAt w k r = i at hEq
      rw [hEq]; exact hPr
    · intro hPr
      refine ⟨lamPat r (ordAt w k r),
        List.mem_map.mpr ⟨ordAt w k r, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hPr⟩, rfl⟩,
        (hLamHolds r _ w k).mpr rfl⟩
  -- 9. Streett pair patterns `posStreettPat r` and `negStreettPat r`!
  let posStreettPat (r : Fin Q) : List (F × F) :=
    (((List.range A.prioBound).filter fun c => decide (c % 2 = 1)).map fun c =>
      (prioAtRankPat r c,
       orList (((List.range c).filter fun c' => decide (c' % 2 = 0)).map fun c' => prioAtRankPat r c'))) ++
    [(Expr.bot, Expr.bot)]
  let negStreettPat (r : Fin Q) : List (F × F) :=
    (((List.range A.prioBound).filter fun c => decide (c % 2 = 0)).map fun c =>
      (prioAtRankPat r c,
       orList (((List.range c).filter fun c' => decide (c' % 2 = 1)).map fun c' => prioAtRankPat r c'))) ++
    [(Expr.bot, Expr.bot)]
  have hPosPP : ∀ r pq, pq ∈ posStreettPat r → PurePast pq.1 ∧ PurePast pq.2 := by
    intro r pq hpq
    rcases List.mem_append.mp hpq with hm | hBot
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨hPrioRankPP r c, purePast_orList (fun f hf => by obtain ⟨c', _, rfl⟩ := List.mem_map.mp hf; exact hPrioRankPP r c')⟩
    · simp only [List.mem_singleton] at hBot; subst hBot; exact ⟨.bot, .bot⟩
  have hPosAtoms : ∀ r pq, pq ∈ posStreettPat r →
      (∀ q ∈ LinearWords.atoms pq.1, q < m) ∧ (∀ q ∈ LinearWords.atoms pq.2, q < m) := by
    intro r pq hpq
    rcases List.mem_append.mp hpq with hm | hBot
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨hPrioRankAtoms r c, atoms_orList (fun f hf => by obtain ⟨c', _, rfl⟩ := List.mem_map.mp hf; exact hPrioRankAtoms r c')⟩
    · simp only [List.mem_singleton] at hBot; subst hBot
      exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  have hNegPP : ∀ r pq, pq ∈ negStreettPat r → PurePast pq.1 ∧ PurePast pq.2 := by
    intro r pq hpq
    rcases List.mem_append.mp hpq with hm | hBot
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨hPrioRankPP r c, purePast_orList (fun f hf => by obtain ⟨c', _, rfl⟩ := List.mem_map.mp hf; exact hPrioRankPP r c')⟩
    · simp only [List.mem_singleton] at hBot; subst hBot; exact ⟨.bot, .bot⟩
  have hNegAtoms : ∀ r pq, pq ∈ negStreettPat r →
      (∀ q ∈ LinearWords.atoms pq.1, q < m) ∧ (∀ q ∈ LinearWords.atoms pq.2, q < m) := by
    intro r pq hpq
    rcases List.mem_append.mp hpq with hm | hBot
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
      exact ⟨hPrioRankAtoms r c, atoms_orList (fun f hf => by obtain ⟨c', _, rfl⟩ := List.mem_map.mp hf; exact hPrioRankAtoms r c')⟩
    · simp only [List.mem_singleton] at hBot; subst hBot
      exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  -- 10. Pattern formula `PsiPat r`!
  let PsiPat (r : Fin Q) : F :=
    orList ((List.finRange Q).map fun i => conj (lamPat r i) (rhoPat i))
  have hPsiLin : ∀ r, Linear (PsiPat r) := fun r =>
    linear_orList (fun f hf => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      exact .conj (purePast_linear (hLamPP r i)) (hRhoLin i))
  have hPsiHolds : ∀ r w k, LinearWords.holds w (PsiPat r) k ↔
      LinearWords.holds w (rhoPat (ordAt w k r)) k := by
    intro r w k
    rw [holds_orList_word]
    constructor
    · rintro ⟨f, hf, hfw⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
      have hEq := (hLamHolds r i w k).mp hfw.1
      change ordAt w k r = i at hEq
      rw [hEq]; exact hfw.2
    · intro hR
      refine ⟨conj (lamPat r (ordAt w k r)) (rhoPat (ordAt w k r)),
        List.mem_map.mpr ⟨ordAt w k r, List.mem_finRange _, rfl⟩,
        (hLamHolds r _ w k).mpr rfl, hR⟩
  -- 11. Convert all pure-past formulas to `HistoryTests.Test n` via `purePastToTest T.inputs a0`!
  let toTest (f : F) : Test n := purePastToTest T.inputs a0 f
  let lamTest (r i : Fin Q) : Test n := toTest (lamPat r i)
  let initRankTest (r : Fin Q) : Test n := toTest (initRankPat r)
  let dStepTest (r s : Fin Q) : Test n := toTest (dStepPat r s)
  let dDropTest (r : Fin Q) : Test n := toTest (dDropPat r)
  let posStreettTest (r : Fin Q) : List (Test n × Test n) :=
    (posStreettPat r).map fun pq => (toTest pq.1, toTest pq.2)
  let negStreettTest (r : Fin Q) : List (Test n × Test n) :=
    (negStreettPat r).map fun pq => (toTest pq.1, toTest pq.2)
  let PsiF (r : Fin Q) : F :=
    orList ((List.finRange Q).map fun i => conj (lamTest r i).state.val ((rhoPat i).subst img))
  -- Key equivalence: `Proves (iffF (PsiF r) ((PsiPat r).subst img))`!
  have hPsiEq : ∀ r, Proves (iffF (PsiF r) ((PsiPat r).subst img)) := by
    intro r
    rw [subst_orList, List.map_map]
    apply proves_iff_orList (by simp)
    intro idx h1 h2
    simp only [List.getElem_map, List.length_map, List.length_finRange] at h1 h2 ⊢
    let i := (List.finRange Q)[idx]'(by simp only [List.length_finRange]; omega)
    exact proves_iff_conj (purePastToTest_proves_iff T.inputs a0 (hLamPP r i) (hLamAtoms r i))
      (tautology _ (by simp))
  -- Key equivalence for `streettTail`:
  let streettTailPat (pairs : List (F × F)) : F :=
    andList (pairs.map fun pq => imp (always (eventually pq.1)) (always (eventually pq.2)))
  have hStreettEq : ∀ (pairs : List (F × F)),
      (∀ pq ∈ pairs, PurePast pq.1 ∧ PurePast pq.2) →
      (∀ pq ∈ pairs, (∀ q ∈ LinearWords.atoms pq.1, q < m) ∧ (∀ q ∈ LinearWords.atoms pq.2, q < m)) →
      Proves (iffF (streettTail (pairs.map fun pq => (toTest pq.1, toTest pq.2)))
        ((streettTailPat pairs).subst img)) := by
    intro pairs hPP hAt
    unfold streettTail streettTailPat
    rw [subst_andList, List.map_map, List.map_map]
    apply proves_iff_andList (by simp)
    intro idx h1 h2
    simp only [List.length_map] at h1 h2
    simp only [List.getElem_map, Function.comp_apply, streettPairFormula, Expr.subst, imp, always, eventually, top]
    let pq := pairs[idx]'h1
    have hMem : pq ∈ pairs := List.getElem_mem h1
    have h1Iff := purePastToTest_proves_iff T.inputs a0 (hPP pq hMem).1 (hAt pq hMem).1
    have h2Iff := purePastToTest_proves_iff T.inputs a0 (hPP pq hMem).2 (hAt pq hMem).2
    exact proves_iff_imp (proves_iff_always (proves_iff_eventually h1Iff))
      (proves_iff_always (proves_iff_eventually h2Iff))
  have hStreettLin : ∀ (pairs : List (F × F)),
      (∀ pq ∈ pairs, PurePast pq.1 ∧ PurePast pq.2) → Linear (streettTailPat pairs) := fun pairs hPP =>
    linear_andList (fun f hf => by
      obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hf
      exact linear_streettPair _ _ (purePast_linear (hPP pq hpq).1) (purePast_linear (hPP pq hpq).2))
  -- Helper: if `always (neg (dDropPat r))` holds at `(w, k)`, then rank `r` tracks `runAt A.dfa (ordAt w k r)`!
  have hNoDropTrack : ∀ (r : Fin Q) (w : Word) (k : Nat),
      LinearWords.holds w (always (neg (dDropPat r))) k →
      ∀ d, ordAt w (k + d) r = runAt A.dfa (ordAt w k r) (fun u => wordLetter m w (k + u)) d := by
    intro r w k hNoDrop d
    induction d with
    | zero => rfl
    | succ d ih =>
      have hND : ¬ LinearWords.holds w (dDropPat r) (k + d) := (holds_always ..).mp hNoDrop (k + d) (by omega)
      -- By `nextOrder_rank_nonincreasing`, `A.dfa.step (ordAt w (k + d) r) (wordLetter m w (k + d))` sits at some `s ≤ r`!
      have hRank := nextOrder_rank_nonincreasing (fun q => A.dfa.step q (wordLetter m w (k + d)))
        (ordSeq A.dfa (wordLetter m w) (k + d)) (List.finRange Q)
        (List.getElem?_eq_getElem (by rw [(ordSeq_perm A.dfa _ (k + d)).1]; exact r.isLt))
      obtain ⟨nextR, hLe, hNextAt⟩ := hRank
      obtain ⟨hNextLt, hNextGet⟩ := List.getElem?_eq_some_iff.mp hNextAt
      have hsLt : nextR < Q := by have := r.isLt; omega
      let s : Fin Q := ⟨nextR, hsLt⟩
      have hDStepS : LinearWords.holds w (dStepPat r s) (k + d) :=
        (hDStepHolds r s w (k + d)).mpr hNextGet
      have hEqSR : s = r := by
        by_cases hlt : s.val < r.val
        · exfalso
          apply hND
          rw [holds_orList_word]
          exact ⟨dStepPat r s,
            List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_finRange s, decide_eq_true hlt⟩, rfl⟩,
            hDStepS⟩
        · have hsVal : s.val = nextR := rfl
          exact Fin.ext (by omega)
      rw [hEqSR] at hDStepS
      have hStep := (hDStepHolds r r w (k + d)).mp hDStepS
      change ordAt w (k + d + 1) r = A.dfa.step (ordAt w (k + d) r) (wordLetter m w (k + d)) at hStep
      rw [Nat.add_succ]
      change ordAt w (k + d + 1) r = A.dfa.step (runAt A.dfa (ordAt w k r) (fun u => wordLetter m w (k + u)) d) (wordLetter m w (k + d))
      rw [hStep, ih]
  -- Assemble the `AutomatonPackage n T`!
  exact
    { numRanks := Q
      numRanks_pos := hQ
      Psi := PsiF
      initRank := initRankTest
      dStep := dStepTest
      dDrop := dDropTest
      posStreett := posStreettTest
      negStreett := negStreettTest
      posStreett_nonempty := fun r => by simp [posStreettTest, posStreettPat]
      negStreett_nonempty := fun r => by simp [negStreettTest, negStreettPat]
      initRank_leaves := fun r => purePastToTest_leaves T.inputs a0 ha0 (hLamPP r A.q0)
      dStep_leaves := fun r s => purePastToTest_leaves T.inputs a0 ha0 (hDStepPP r s)
      dDrop_leaves := fun r => purePastToTest_leaves T.inputs a0 ha0 (hDDropPP r)
      posStreett_leaves := fun r pq hpq => by
        obtain ⟨raw, hRaw, rfl⟩ := List.mem_map.mp hpq
        exact ⟨purePastToTest_leaves T.inputs a0 ha0 (hPosPP r raw hRaw).1,
               purePastToTest_leaves T.inputs a0 ha0 (hPosPP r raw hRaw).2⟩
      negStreett_leaves := fun r pq hpq => by
        obtain ⟨raw, hRaw, rfl⟩ := List.mem_map.mp hpq
        exact ⟨purePastToTest_leaves T.inputs a0 ha0 (hNegPP r raw hRaw).1,
               purePastToTest_leaves T.inputs a0 ha0 (hNegPP r raw hRaw).2⟩
      initRank_cover := by
        let pat := orList ((List.finRange Q).map initRankPat)
        have hLin : Linear pat := linear_orList (fun f hf => by
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf; exact purePast_linear (hLamPP r A.q0))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k => by
          rw [holds_orList_word]
          have hP := ordSeq_perm A.dfa (wordLetter m w) k
          have hMem := mem_of_nodup_length_eq hP.1 hP.2 A.q0
          obtain ⟨rVal, hrLt, hrEq⟩ := List.getElem_of_mem hMem
          have hrLtQ : rVal < Q := by omega
          let r : Fin Q := ⟨rVal, hrLtQ⟩
          exact ⟨initRankPat r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, (hLamHolds r A.q0 w k).mpr hrEq⟩
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hEq : Proves (iffF (orList ((List.finRange Q).map fun r => (initRankTest r).state.val)) (pat.subst img)) := by
          rw [subst_orList, List.map_map]
          apply proves_iff_orList (by simp)
          intro idx h1 h2
          simp only [List.getElem_map, List.length_map, List.length_finRange] at h1 h2 ⊢
          let r := (List.finRange Q)[idx]'(by simp only [List.length_finRange]; omega)
          exact purePastToTest_proves_iff T.inputs a0 (hLamPP r A.q0) (hLamAtoms r A.q0)
        exact fromTwo hProvPat hEq (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1)
      initRank_equiv := fun r => by
        let pat := imp (initRankPat r) (iffF (PsiPat r) T.pattern)
        have hLin : Linear pat := linearImp (purePast_linear (hLamPP r A.q0))
          (linearIff (hPsiLin r) (future_linear T.isFuture))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k => by
          simp only [pat, holds_imp, holds_iffF]
          intro hInit
          have hEqQ0 : ordAt w k r = A.q0 := (hLamHolds r A.q0 w k).mp hInit
          rw [hPsiHolds r w k, hEqQ0, hRhoHolds A.q0 w k]
          have hSh := future_holds_shift T.isFuture w k 0
          simp only [Nat.add_zero] at hSh
          rw [hSh, ← hAAcc (fun t => w (k + t))]
          have hWL : wordLetter m (fun t => w (k + t)) = fun t => wordLetter m w (k + t) := by
            funext t; exact wordLetter_shift m w k t
          rw [hWL]; rfl
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hIff1 := purePastToTest_proves_iff T.inputs a0 (hLamPP r A.q0) (hLamAtoms r A.q0)
        have hIff2 := hPsiEq r
        have hTargetEq : T.pattern.subst img = T.targetFormula := rfl
        have hConv : Proves (iffF (imp (initRankTest r).state.val (iffF (PsiF r) T.targetFormula)) (pat.subst img)) := by
          simp only [pat, Expr.subst, iffF, imp, hTargetEq]
          exact proves_iff_imp hIff1 (proves_iff_iff hIff2 (tautology _ (by simp)))
        exact fromTwo hProvPat hConv (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1)
      dStep_only_le := fun r s hlt => by
        let pat := neg (dStepPat r s)
        have hLin : Linear pat := .neg (purePast_linear (hDStepPP r s))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k hDS => by
          have hEq := (hDStepHolds r s w k).mp hDS
          have hRank := nextOrder_rank_nonincreasing (fun q => A.dfa.step q (wordLetter m w k))
            (ordSeq A.dfa (wordLetter m w) k) (List.finRange Q)
            (List.getElem?_eq_getElem (by rw [(ordSeq_perm A.dfa _ k).1]; exact r.isLt))
          obtain ⟨nextR, hLe, hNextAt⟩ := hRank
          obtain ⟨hNextLt, hNextGet⟩ := List.getElem?_eq_some_iff.mp hNextAt
          have hNd := (ordSeq_perm A.dfa (wordLetter m w) (k + 1)).2
          have h1 := listIdxOf_eq_of_getElem hNd hNextLt (hNextGet ▸ List.getElem_mem hNextLt) hNextGet
          have h2 := listIdxOf_eq_of_getElem hNd (by rw [(ordSeq_perm A.dfa _ (k + 1)).1]; exact s.isLt)
            (hNextGet ▸ List.getElem_mem hNextLt) hEq
          have hEqIdx : nextR = s.val := h1.symm.trans h2
          omega
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hIff := purePastToTest_proves_iff T.inputs a0 (hDStepPP r s) (hDStepAtoms r s)
        exact fromTwo hProvPat hIff (fun _ h1 h2 =>
          (eval_neg ..).mpr (fun h => (eval_neg ..).mp h1 (((eval_iffF ..).mp h2).mp h)))
      dStep_cover := fun r => by
        let pat := orList ((List.finRange Q).map fun s => dStepPat r s)
        have hLin : Linear pat := linear_orList (fun f hf => by
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hf; exact purePast_linear (hDStepPP r s))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k => by
          rw [holds_orList_word]
          have hP := ordSeq_perm A.dfa (wordLetter m w) (k + 1)
          have hMem := mem_of_nodup_length_eq hP.1 hP.2 (A.dfa.step (ordAt w k r) (wordLetter m w k))
          obtain ⟨sVal, hsLt, hsEq⟩ := List.getElem_of_mem hMem
          have hsLtQ : sVal < Q := by omega
          let s : Fin Q := ⟨sVal, hsLtQ⟩
          exact ⟨dStepPat r s, List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩, (hDStepHolds r s w k).mpr hsEq⟩
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hEq : Proves (iffF (orList ((List.finRange Q).map fun s => (dStepTest r s).state.val)) (pat.subst img)) := by
          rw [subst_orList, List.map_map]
          apply proves_iff_orList (by simp)
          intro idx h1 h2
          simp only [List.getElem_map, List.length_map, List.length_finRange] at h1 h2 ⊢
          let s := (List.finRange Q)[idx]'(by simp only [List.length_finRange]; omega)
          exact purePastToTest_proves_iff T.inputs a0 (hDStepPP r s) (hDStepAtoms r s)
        exact fromTwo hProvPat hEq (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1)
      dStep_residual := fun r s => by
        let pat := imp (dStepPat r s) (iffF (PsiPat r) (nextTime (PsiPat s)))
        have hLin : Linear pat := linearImp (purePast_linear (hDStepPP r s))
          (linearIff (hPsiLin r) (.next (hPsiLin s)))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k => by
          simp only [pat, holds_imp, holds_iffF, LinearWords.holds]
          intro hDS
          have hEq := (hDStepHolds r s w k).mp hDS
          change ordAt w (k + 1) s = A.dfa.step (ordAt w k r) (wordLetter m w k) at hEq
          rw [hPsiHolds r w k, hPsiHolds s w (k + 1), hRhoHolds _ w k, hRhoHolds _ w (k + 1)]
          rw [ADPA.acceptsFrom_step A (ordAt w k r) (fun t => wordLetter m w (k + t))]
          simp only [Nat.add_zero]
          rw [← hEq]
          have hShift : (fun t => wordLetter m w (k + (t + 1))) = fun t => wordLetter m w (k + 1 + t) := by
            funext t; congr 1; omega
          rw [hShift]
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hIff1 := purePastToTest_proves_iff T.inputs a0 (hDStepPP r s) (hDStepAtoms r s)
        have hIff2 := hPsiEq r
        have hIff3 := proves_iff_nextTime (hPsiEq s)
        have hConv : Proves (iffF (imp (dStepTest r s).state.val (iffF (PsiF r) (nextTime (PsiF s)))) (pat.subst img)) := by
          simp only [pat, Expr.subst, iffF, imp]
          exact proves_iff_imp hIff1 (proves_iff_iff hIff2 hIff3)
        exact fromTwo hProvPat hConv (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1)
      dDrop_iff := fun r => by
        have hDropIff := purePastToTest_proves_iff T.inputs a0 (hDDropPP r) (hDDropAtoms r)
        have hRhsIff : Proves (iffF
            (orList (((List.finRange Q).filter fun s => decide (s.val < r.val)).map fun s => (dStepTest r s).state.val))
            ((dDropPat r).subst img)) := by
          unfold dDropPat
          rw [subst_orList, List.map_map]
          apply proves_iff_orList (by simp)
          intro idx h1 h2
          simp only [List.length_map] at h1 h2
          simp only [List.getElem_map, Function.comp_apply]
          let s := ((List.finRange Q).filter fun s => decide (s.val < r.val))[idx]'h1
          exact purePastToTest_proves_iff T.inputs a0 (hDStepPP r s) (hDStepAtoms r s)
        exact iff_trans hDropIff (iff_symm hRhsIff)
      pos_tail_equiv := fun r => by
        let pat := imp (always (neg (dDropPat r))) (iffF (PsiPat r) (streettTailPat (posStreettPat r)))
        have hLin : Linear pat := linearImp (linearAlways (.neg (purePast_linear (hDDropPP r))))
          (linearIff (hPsiLin r) (hStreettLin (posStreettPat r) (hPosPP r)))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k => by
          simp only [pat, holds_imp, holds_iffF]
          intro hNoDrop
          have hTrack := hNoDropTrack r w k hNoDrop
          rw [hPsiHolds r w k, hRhoHolds _ w k]
          let seq : Nat → Nat := fun d => A.prio (runAt A.dfa (ordAt w k r) (fun u => wordLetter m w (k + u)) d)
          have hSeqBound : ∀ d, seq d < A.prioBound := fun d => A.prio_lt _
          have hParity := parity_iff_posStreett A.prioBound seq hSeqBound
          -- Match `A.acceptsFrom` with LHS of `hParity` and `streettTailPat (posStreettPat r)` with RHS!
          change (∃ c, c < A.prioBound ∧ c % 2 = 0 ∧ (∀ N, ∃ t, N ≤ t ∧ seq t = c) ∧
            (∀ c', c' < c → ∃ N, ∀ t, N ≤ t → seq t ≠ c')) ↔ _
          rw [hParity]
          -- Unfold `streettTailPat (posStreettPat r)`!
          unfold streettTailPat
          rw [holds_andList_word]
          have hGFAt : ∀ c, LinearWords.holds w (always (eventually (prioAtRankPat r c))) k ↔
              ∀ N, ∃ d, N ≤ d ∧ seq d = c := by
            intro c
            simp only [holds_always, holds_eventually, hPrioRankHolds]
            constructor
            · intro h N
              obtain ⟨t, ht, hEq⟩ := h (k + N) (by omega)
              refine ⟨t - k, by omega, ?_⟩
              have hTr := hTrack (t - k)
              rw [show k + (t - k) = t by omega] at hTr
              simp only [seq, ← hTr]; exact hEq
            · intro h N hN
              obtain ⟨d, hd, hEq⟩ := h (N - k)
              refine ⟨k + d, by omega, ?_⟩
              rw [hTrack d]; exact hEq
          constructor
          · intro hStr f hf
            obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hf
            rw [holds_imp]
            rcases List.mem_append.mp hpq with hm | hBot
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
              obtain ⟨hcLt, hcOdd⟩ := List.mem_filter.mp hc
              intro hGFc
              obtain ⟨c', hc', hc'Even, hInfC'⟩ := hStr c (List.mem_range.mp hcLt) (of_decide_eq_true hcOdd)
                ((hGFAt c).mp hGFc)
              rw [holds_always]
              intro N hN
              rw [holds_eventually]
              obtain ⟨d, hd, hEq⟩ := hInfC' (N - k)
              refine ⟨k + d, by omega, ?_⟩
              rw [holds_orList_word]
              refine ⟨prioAtRankPat r c',
                List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨List.mem_range.mpr hc', decide_eq_true hc'Even⟩, rfl⟩, ?_⟩
              rw [hPrioRankHolds, hTrack d]; exact hEq
            · simp only [List.mem_singleton] at hBot; subst hBot; exact id
          · intro hAll c hcLt hcOdd hInfC
            have hPair := hAll _ (List.mem_map.mpr ⟨_, List.mem_append_left _
              (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hcLt, decide_eq_true hcOdd⟩, rfl⟩), rfl⟩)
            have hGFEven := (holds_imp ..).mp hPair ((hGFAt c).mpr hInfC)
            -- Pigeonhole over finitely many `c' < c` with `c' % 2 = 0`!
            have hExEven : ∃ c' < c, c' % 2 = 0 ∧ ∀ N, ∃ d, N ≤ d ∧ seq d = c' := by
              apply Classical.byContradiction
              intro hNone
              have hBoundC' : ∀ c' : Fin c, ∃ B, c'.val % 2 = 0 → ∀ d, B ≤ d → seq d ≠ c'.val := by
                intro c'
                by_cases hE : c'.val % 2 = 0
                · have hNotInf : ¬ ∀ N, ∃ d, N ≤ d ∧ seq d = c'.val := fun hI => hNone ⟨c'.val, c'.isLt, hE, hI⟩
                  have hExB : ∃ B, ∀ d, B ≤ d → seq d ≠ c'.val := Classical.byContradiction (fun hno => hNotInf fun N =>
                    Classical.byContradiction (fun hno2 => hno ⟨N, fun d hd hEq => hno2 ⟨d, hd, hEq⟩⟩))
                  obtain ⟨B, hB⟩ := hExB; exact ⟨B, fun _ => hB⟩
                · exact ⟨0, fun h => (hE h).elim⟩
              let Bmax := (List.finRange c).foldl (fun acc x => max acc (Classical.choose (hBoundC' x))) 0
              have hGeB : ∀ x : Fin c, Classical.choose (hBoundC' x) ≤ Bmax := by
                have hAux : ∀ (xs : List (Fin c)) (acc : Nat),
                    acc ≤ xs.foldl (fun a x => max a (Classical.choose (hBoundC' x))) acc ∧
                    ∀ x ∈ xs, Classical.choose (hBoundC' x) ≤ xs.foldl (fun a x => max a (Classical.choose (hBoundC' x))) acc := by
                  intro xs
                  induction xs with
                  | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
                  | cons y ys ih =>
                    intro acc
                    have h1 := ih (max acc (Classical.choose (hBoundC' y)))
                    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | hy
                    · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
                    · exact h1.2 x hy
                exact fun x => (hAux (List.finRange c) 0).2 x (List.mem_finRange x)
              obtain ⟨t, ht, hOr⟩ := (holds_eventually ..).mp ((holds_always ..).mp hGFEven (k + Bmax) (by omega))
              obtain ⟨g, hg, hgw⟩ := (holds_orList_word w t _).mp hOr
              obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hg
              obtain ⟨hc'Lt, hc'Even⟩ := List.mem_filter.mp hc'
              have hc'LtC : c' < c := List.mem_range.mp hc'Lt
              have hSeqEq : seq (t - k) = c' := by
                have hTr := hTrack (t - k)
                rw [show k + (t - k) = t by omega] at hTr
                simp only [seq, ← hTr]
                exact (hPrioRankHolds r c' w t).mp hgw
              exact Classical.choose_spec (hBoundC' ⟨c', hc'LtC⟩) (of_decide_eq_true hc'Even) (t - k)
                (Nat.le_trans (hGeB ⟨c', hc'LtC⟩) (by omega)) hSeqEq
            exact hExEven
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hIffDrop := proves_iff_always (proves_iff_neg (purePastToTest_proves_iff T.inputs a0 (hDDropPP r) (hDDropAtoms r)))
        have hIffPsi := hPsiEq r
        have hIffStr := hStreettEq (posStreettPat r) (hPosPP r) (hPosAtoms r)
        have hConv : Proves (iffF
            (imp (always (neg (dDropTest r).state.val)) (iffF (PsiF r) (streettTail (posStreettTest r))))
            (pat.subst img)) := by
          simp only [pat, Expr.subst, iffF, imp, always]
          exact proves_iff_imp hIffDrop (proves_iff_iff hIffPsi hIffStr)
        exact fromTwo hProvPat hConv (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1)
      neg_tail_equiv := fun r => by
        let pat := imp (always (neg (dDropPat r))) (iffF (neg (PsiPat r)) (streettTailPat (negStreettPat r)))
        have hLin : Linear pat := linearImp (linearAlways (.neg (purePast_linear (hDDropPP r))))
          (linearIff (.neg (hPsiLin r)) (hStreettLin (negStreettPat r) (hNegPP r)))
        have hValid : ∀ w k, LinearWords.holds w pat k := fun w k => by
          simp only [pat, holds_imp, holds_iffF, LinearWords.holds]
          intro hNoDrop
          have hTrack := hNoDropTrack r w k hNoDrop
          rw [hPsiHolds r w k, hRhoHolds _ w k]
          let seq : Nat → Nat := fun d => A.prio (runAt A.dfa (ordAt w k r) (fun u => wordLetter m w (k + u)) d)
          have hSeqBound : ∀ d, seq d < A.prioBound := fun d => A.prio_lt _
          have hParity := not_parity_iff_negStreett A.prioBound seq hSeqBound
          change (¬ ∃ c, c < A.prioBound ∧ c % 2 = 0 ∧ (∀ N, ∃ t, N ≤ t ∧ seq t = c) ∧
            (∀ c', c' < c → ∃ N, ∀ t, N ≤ t → seq t ≠ c')) ↔ _
          rw [hParity]
          unfold streettTailPat
          rw [holds_andList_word]
          have hGFAt : ∀ c, LinearWords.holds w (always (eventually (prioAtRankPat r c))) k ↔
              ∀ N, ∃ d, N ≤ d ∧ seq d = c := by
            intro c
            simp only [holds_always, holds_eventually, hPrioRankHolds]
            constructor
            · intro h N
              obtain ⟨t, ht, hEq⟩ := h (k + N) (by omega)
              refine ⟨t - k, by omega, ?_⟩
              have hTr := hTrack (t - k)
              rw [show k + (t - k) = t by omega] at hTr
              simp only [seq, ← hTr]; exact hEq
            · intro h N hN
              obtain ⟨d, hd, hEq⟩ := h (N - k)
              refine ⟨k + d, by omega, ?_⟩
              rw [hTrack d]; exact hEq
          constructor
          · intro hStr f hf
            obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hf
            rw [holds_imp]
            rcases List.mem_append.mp hpq with hm | hBot
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
              obtain ⟨hcLt, hcEven⟩ := List.mem_filter.mp hc
              intro hGFc
              obtain ⟨c', hc', hc'Odd, hInfC'⟩ := hStr c (List.mem_range.mp hcLt) (of_decide_eq_true hcEven)
                ((hGFAt c).mp hGFc)
              rw [holds_always]
              intro N hN
              rw [holds_eventually]
              obtain ⟨d, hd, hEq⟩ := hInfC' (N - k)
              refine ⟨k + d, by omega, ?_⟩
              rw [holds_orList_word]
              refine ⟨prioAtRankPat r c',
                List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨List.mem_range.mpr hc', decide_eq_true hc'Odd⟩, rfl⟩, ?_⟩
              rw [hPrioRankHolds, hTrack d]; exact hEq
            · simp only [List.mem_singleton] at hBot; subst hBot; exact id
          · intro hAll c hcLt hcEven hInfC
            have hPair := hAll _ (List.mem_map.mpr ⟨_, List.mem_append_left _
              (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_range.mpr hcLt, decide_eq_true hcEven⟩, rfl⟩), rfl⟩)
            have hGFOdd := (holds_imp ..).mp hPair ((hGFAt c).mpr hInfC)
            have hExOdd : ∃ c' < c, c' % 2 = 1 ∧ ∀ N, ∃ d, N ≤ d ∧ seq d = c' := by
              apply Classical.byContradiction
              intro hNone
              have hBoundC' : ∀ c' : Fin c, ∃ B, c'.val % 2 = 1 → ∀ d, B ≤ d → seq d ≠ c'.val := by
                intro c'
                by_cases hO : c'.val % 2 = 1
                · have hNotInf : ¬ ∀ N, ∃ d, N ≤ d ∧ seq d = c'.val := fun hI => hNone ⟨c'.val, c'.isLt, hO, hI⟩
                  have hExB : ∃ B, ∀ d, B ≤ d → seq d ≠ c'.val := Classical.byContradiction (fun hno => hNotInf fun N =>
                    Classical.byContradiction (fun hno2 => hno ⟨N, fun d hd hEq => hno2 ⟨d, hd, hEq⟩⟩))
                  obtain ⟨B, hB⟩ := hExB; exact ⟨B, fun _ => hB⟩
                · exact ⟨0, fun h => (hO h).elim⟩
              let Bmax := (List.finRange c).foldl (fun acc x => max acc (Classical.choose (hBoundC' x))) 0
              have hGeB : ∀ x : Fin c, Classical.choose (hBoundC' x) ≤ Bmax := by
                have hAux : ∀ (xs : List (Fin c)) (acc : Nat),
                    acc ≤ xs.foldl (fun a x => max a (Classical.choose (hBoundC' x))) acc ∧
                    ∀ x ∈ xs, Classical.choose (hBoundC' x) ≤ xs.foldl (fun a x => max a (Classical.choose (hBoundC' x))) acc := by
                  intro xs
                  induction xs with
                  | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
                  | cons y ys ih =>
                    intro acc
                    have h1 := ih (max acc (Classical.choose (hBoundC' y)))
                    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | hy
                    · exact Nat.le_trans (Nat.le_max_right _ _) h1.1
                    · exact h1.2 x hy
                exact fun x => (hAux (List.finRange c) 0).2 x (List.mem_finRange x)
              obtain ⟨t, ht, hOr⟩ := (holds_eventually ..).mp ((holds_always ..).mp hGFOdd (k + Bmax) (by omega))
              obtain ⟨g, hg, hgw⟩ := (holds_orList_word w t _).mp hOr
              obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hg
              obtain ⟨hc'Lt, hc'Odd⟩ := List.mem_filter.mp hc'
              have hc'LtC : c' < c := List.mem_range.mp hc'Lt
              have hSeqEq : seq (t - k) = c' := by
                have hTr := hTrack (t - k)
                rw [show k + (t - k) = t by omega] at hTr
                simp only [seq, ← hTr]
                exact (hPrioRankHolds r c' w t).mp hgw
              exact Classical.choose_spec (hBoundC' ⟨c', hc'LtC⟩) (of_decide_eq_true hc'Odd) (t - k)
                (Nat.le_trans (hGeB ⟨c', hc'LtC⟩) (by omega)) hSeqEq
            exact hExOdd
        have hProvPat : Proves (pat.subst img) := proves_subst_of_word_valid hLin hValid img
        have hIffDrop := proves_iff_always (proves_iff_neg (purePastToTest_proves_iff T.inputs a0 (hDDropPP r) (hDDropAtoms r)))
        have hIffPsi := proves_iff_neg (hPsiEq r)
        have hIffStr := hStreettEq (negStreettPat r) (hNegPP r) (hNegAtoms r)
        have hConv : Proves (iffF
            (imp (always (neg (dDropTest r).state.val)) (iffF (neg (PsiF r)) (streettTail (negStreettTest r))))
            (pat.subst img)) := by
          simp only [pat, Expr.subst, iffF, imp, always]
          exact proves_iff_imp hIffDrop (proves_iff_iff hIffPsi hIffStr)
        exact fromTwo hProvPat hConv (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1) }

/-- Build an `AutomatonPackage n T` unconditionally for any `LinearFutureTarget n`! -/
noncomputable def buildAutomatonPackage (T : LinearFutureTarget n) : AutomatonPackage n T :=
  let hExA := future_to_adpa T.inputs.length T.isFuture T.atoms_bound
  let A := Classical.choose hExA
  buildAutomatonPackageOf T A (Classical.choose_spec hExA) (buildOrdPatterns n T.inputs.length A)

/-- Unconditional Section 6 automaton provider! -/
noncomputable def defaultAutomatonProvider (n : Nat) : AutomatonProvider n :=
  buildAutomatonPackage

/-! ### 5. Unconditional Theorem 1.1(2): Original-Language Weak Completeness -/

/-- Unconditional state realization for any consistent original-language (`hasPast = false`)
    state formula at position `0` (standard memoryful CGS semantics). -/
theorem original_state_realization (phi : F) (hState : Formula.isState phi = true)
    (hNoPast : phi.hasPast = false) (hCons : Consistent phi) :
    ∃ (game : Game.{u} n) (word : game.Path), game.Holds phi word 0 :=
  orig_state_realization_given_provider.{u} (defaultAutomatonProvider n) phi hState hNoPast hCons

/-- **Theorem 1.1(2)**: Unconditional weak completeness of `\sys` on the original `ATL*`
    language (`hasPast = false`) under standard memoryful CGS semantics (validity at position `0`). -/
theorem original_weak_completeness_standard (f : F) (hNoPast : f.hasPast = false)
    (hValid0 : ∀ (game : Game.{u} n) (word : game.Path), game.Holds f word 0) :
    Proves f :=
  orig_weak_completeness_given_provider.{u} (defaultAutomatonProvider n) f hNoPast hValid0

/-- Corollary: original-language weak completeness under history-preserving validity (`Valid`). -/
theorem original_weak_completeness (f : F) (hNoPast : f.hasPast = false)
    (hValid : Valid.{u} f) :
    Proves f :=
  original_weak_completeness_standard.{u} f hNoPast (fun game word => hValid game word 0)

end PackageConstruction

end ATLstarPast.AperiodicAutomata
