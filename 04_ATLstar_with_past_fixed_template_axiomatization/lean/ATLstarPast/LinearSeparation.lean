import ATLstarPast.OriginAndPastState

/-!
# Linear Separation Theorem on `(ℕ, <)` (Section 12.1 & Appendix A.3)

We formalize Gabbay's syntactic separation theorem for linear-time temporal logic with
past (`X`, `U`, `Y`, `S`) over `LinearWords.Word = Nat → Nat → Prop`, working via the
strict basis `StrictLinear` (`U⁺`, `S⁺`).

Main exports:
- `SeparatedFormula`: boolean combination of `PastMonitor.Future` and `LinearWords.PurePast`.
- `linear_separation`: every `LinearWords.Linear` formula `f` is word-equivalent (at every
  position `k : Nat`) to a `SeparatedFormula` `g` using only atoms occurring in `f`.
- `linear_separation_proves`: for any substitution `img : Nat → Formula n`,
  `Proves (iffF (f.subst img) (g.subst img))`.
- `pureFutureAtZero`: every `LinearWords.Linear` formula `f` is equivalent at position `0`
  to a `PastMonitor.Future` formula `f0` using only atoms occurring in `f`.
-/

namespace ATLstarPast.LinearSeparation

open Expr BooleanReasoning LinearCompleteness LinearWords PastMonitor OriginAndPastState

/-! ### 1. Strict linear temporal language (`U⁺`, `S⁺`) -/

inductive StrictLinear where
  | atom (p : Nat)
  | bot
  | neg (a : StrictLinear)
  | conj (a b : StrictLinear)
  | sUntil (a b : StrictLinear)
  | sSince (a b : StrictLinear)
  deriving DecidableEq, Repr

namespace StrictLinear

def top : StrictLinear := .neg .bot
def disj (a b : StrictLinear) : StrictLinear := .neg (.conj (.neg a) (.neg b))
def imp (a b : StrictLinear) : StrictLinear := disj (.neg a) b

def size : StrictLinear → Nat
  | .atom _ | .bot => 1
  | .neg a => a.size + 1
  | .conj a b | .sUntil a b | .sSince a b => a.size + b.size + 1

def sholds (w : Word) : StrictLinear → Nat → Prop
  | .atom p, k => w k p
  | .bot, _ => False
  | .neg a, k => ¬ sholds w a k
  | .conj a b, k => sholds w a k ∧ sholds w b k
  | .sUntil a b, k =>
      ∃ j, k < j ∧ sholds w b j ∧ ∀ i, k < i → i < j → sholds w a i
  | .sSince a b, k =>
      ∃ j, j < k ∧ sholds w b j ∧ ∀ i, j < i → i < k → sholds w a i

@[simp] theorem sholds_top (w : Word) (k : Nat) : sholds w top k ↔ True := by
  simp [top, sholds]

@[simp] theorem sholds_disj (w : Word) (a b : StrictLinear) (k : Nat) :
    sholds w (disj a b) k ↔ sholds w a k ∨ sholds w b k := by
  simp only [disj, sholds]
  by_cases ha : sholds w a k <;> by_cases hb : sholds w b k <;> simp [ha, hb]

@[simp] theorem sholds_imp (w : Word) (a b : StrictLinear) (k : Nat) :
    sholds w (imp a b) k ↔ (sholds w a k → sholds w b k) := by
  simp only [imp, sholds_disj, sholds]
  by_cases ha : sholds w a k <;> by_cases hb : sholds w b k <;> simp [ha, hb]

inductive PureFutureS : StrictLinear → Prop where
  | atom (p : Nat) : PureFutureS (.atom p)
  | bot : PureFutureS .bot
  | neg {a} : PureFutureS a → PureFutureS (.neg a)
  | conj {a b} : PureFutureS a → PureFutureS b → PureFutureS (.conj a b)
  | sUntil {a b} : PureFutureS a → PureFutureS b → PureFutureS (.sUntil a b)

inductive PurePastS : StrictLinear → Prop where
  | atom (p : Nat) : PurePastS (.atom p)
  | bot : PurePastS .bot
  | neg {a} : PurePastS a → PurePastS (.neg a)
  | conj {a b} : PurePastS a → PurePastS b → PurePastS (.conj a b)
  | sSince {a b} : PurePastS a → PurePastS b → PurePastS (.sSince a b)

inductive SeparatedS : StrictLinear → Prop where
  | fut {a} : PureFutureS a → SeparatedS a
  | past {a} : PurePastS a → SeparatedS a
  | neg {a} : SeparatedS a → SeparatedS (.neg a)
  | conj {a b} : SeparatedS a → SeparatedS b → SeparatedS (.conj a b)

theorem SeparatedS.top : SeparatedS top := .neg (.fut .bot)
theorem SeparatedS.disj {a b} (ha : SeparatedS a) (hb : SeparatedS b) : SeparatedS (disj a b) :=
  .neg (.conj (.neg ha) (.neg hb))
theorem SeparatedS.imp {a b} (ha : SeparatedS a) (hb : SeparatedS b) : SeparatedS (imp a b) :=
  .disj (.neg ha) hb

theorem PureFutureS.top : PureFutureS top := .neg .bot
theorem PureFutureS.disj {a b} (ha : PureFutureS a) (hb : PureFutureS b) : PureFutureS (disj a b) :=
  .neg (.conj (.neg ha) (.neg hb))

theorem PurePastS.top : PurePastS top := .neg .bot
theorem PurePastS.disj {a b} (ha : PurePastS a) (hb : PurePastS b) : PurePastS (disj a b) :=
  .neg (.conj (.neg ha) (.neg hb))

def AtomsIn (P : Nat → Prop) : StrictLinear → Prop
  | .atom p => P p
  | .bot => True
  | .neg a => AtomsIn P a
  | .conj a b | .sUntil a b | .sSince a b => AtomsIn P a ∧ AtomsIn P b

theorem AtomsIn.top {P} : AtomsIn P top := trivial
theorem AtomsIn.disj {P a b} (ha : AtomsIn P a) (hb : AtomsIn P b) : AtomsIn P (disj a b) := ⟨ha, hb⟩
theorem AtomsIn.imp {P a b} (ha : AtomsIn P a) (hb : AtomsIn P b) : AtomsIn P (imp a b) := ⟨ha, hb⟩

/-! ### 2. Finite bounded-interval extremal lemmas on `ℕ` -/

private theorem exists_min_in_interval {P : Nat → Prop} {lo hi : Nat}
    (hEx : ∃ x, lo < x ∧ x < hi ∧ P x) :
    ∃ m, lo < m ∧ m < hi ∧ P m ∧ ∀ y, lo < y → y < m → ¬ P y := by
  classical
  induction hi with
  | zero => obtain ⟨x, _, hx, _⟩ := hEx; omega
  | succ hi ih =>
    by_cases hPrev : ∃ x, lo < x ∧ x < hi ∧ P x
    · obtain ⟨m, hm1, hm2, hPm, hmin⟩ := ih hPrev
      exact ⟨m, hm1, by omega, hPm, hmin⟩
    · obtain ⟨x, hx1, hx2, hPx⟩ := hEx
      have hxEq : x = hi := by
        by_cases hlt : x < hi
        · exact (hPrev ⟨x, hx1, hlt, hPx⟩).elim
        · omega
      subst hxEq
      exact ⟨x, hx1, by omega, hPx, fun y hy1 hy2 hPy => hPrev ⟨y, hy1, hy2, hPy⟩⟩

private theorem exists_max_in_interval {P : Nat → Prop} {lo hi : Nat}
    (hEx : ∃ x, lo < x ∧ x < hi ∧ P x) :
    ∃ m, lo < m ∧ m < hi ∧ P m ∧ ∀ y, m < y → y < hi → ¬ P y := by
  classical
  induction hi with
  | zero => obtain ⟨x, _, hx, _⟩ := hEx; omega
  | succ hi ih =>
    by_cases hTop : lo < hi ∧ P hi
    · exact ⟨hi, hTop.1, by omega, hTop.2, fun y hy1 hy2 => by omega⟩
    · have hPrev : ∃ x, lo < x ∧ x < hi ∧ P x := by
        obtain ⟨x, hx1, hx2, hPx⟩ := hEx
        by_cases hlt : x < hi
        · exact ⟨x, hx1, hlt, hPx⟩
        · have hEq : x = hi := by omega
          exact (hTop ⟨hEq ▸ hx1, hEq ▸ hPx⟩).elim
      obtain ⟨m, hm1, hm2, hPm, hmax⟩ := ih hPrev
      refine ⟨m, hm1, by omega, hPm, fun y hy1 hy2 hPy => ?_⟩
      by_cases hlt : y < hi
      · exact hmax y hy1 hlt hPy
      · have hEq : y = hi := by omega
        exact hTop ⟨by omega, hEq ▸ hPy⟩

/-! ### 3. The Six Gabbay Elimination Identities on `(ℕ, <)` -/

/-- Identity 1 (Right Positive, future): pull `a S⁺ b` out of the right of `p U⁺ (q ∧ (a S⁺ b))`. -/
theorem elim_until_right_pos (w : Word) (p q a b : StrictLinear) (k : Nat) :
    sholds w (.sUntil p (.conj q (.sSince a b))) k ↔
      sholds w (disj
        (.sUntil p (.conj p (.conj b (.sUntil (.conj p a) q))))
        (disj
          (.conj b (.sUntil (.conj p a) q))
          (.conj a (.conj (.sSince a b) (.sUntil (.conj p a) q))))) k := by
  simp only [sholds_disj, sholds]
  constructor
  · rintro ⟨j, hkj, ⟨hqj, ⟨m, hmj, hbm, hma⟩⟩, hp⟩
    by_cases hmk : k < m
    · left
      refine ⟨m, hmk, ⟨hp m hmk hmj, hbm, ⟨j, hmj, hqj, fun i hi1 hi2 =>
        ⟨hp i (by omega) hi2, hma i hi1 hi2⟩⟩⟩, fun i hi1 hi2 => hp i hi1 (by omega)⟩
    · by_cases hmeq : m = k
      · right; left
        subst hmeq
        exact ⟨hbm, ⟨j, hkj, hqj, fun i hi1 hi2 => ⟨hp i hi1 hi2, hma i hi1 hi2⟩⟩⟩
      · right; right
        have hmlt : m < k := by omega
        exact ⟨hma k hmlt hkj, ⟨m, hmlt, hbm, fun i hi1 hi2 => hma i hi1 (by omega)⟩,
          ⟨j, hkj, hqj, fun i hi1 hi2 => ⟨hp i hi1 hi2, hma i (by omega) hi2⟩⟩⟩
  · rintro (⟨m, hkm, ⟨hpm, hbm, ⟨j, hmj, hqj, hpa⟩⟩, hp⟩ |
      ⟨hbk, ⟨j, hkj, hqj, hpa⟩⟩ |
      ⟨hak, ⟨m, hmk, hbm, hma⟩, ⟨j, hkj, hqj, hpa⟩⟩)
    · refine ⟨j, by omega, ⟨hqj, ⟨m, hmj, hbm, fun i hi1 hi2 => (hpa i hi1 hi2).2⟩⟩, fun i hi1 hi2 => ?_⟩
      by_cases him : i < m
      · exact hp i hi1 him
      · by_cases hieq : i = m
        · exact hieq ▸ hpm
        · exact (hpa i (by omega) hi2).1
    · exact ⟨j, hkj, ⟨hqj, ⟨k, hkj, hbk, fun i hi1 hi2 => (hpa i hi1 hi2).2⟩⟩,
        fun i hi1 hi2 => (hpa i hi1 hi2).1⟩
    · refine ⟨j, hkj, ⟨hqj, ⟨m, by omega, hbm, fun i hi1 hi2 => ?_⟩⟩,
        fun i hi1 hi2 => (hpa i hi1 hi2).1⟩
      by_cases hik : i < k
      · exact hma i hi1 hik
      · by_cases hieq : i = k
        · exact hieq ▸ hak
        · exact (hpa i (by omega) hi2).2

/-- Identity 2 (Right Negative, future): pull `¬(a S⁺ b)` out of the right of `p U⁺ (q ∧ ¬(a S⁺ b))`. -/
theorem elim_until_right_neg (w : Word) (p q a b : StrictLinear) (k : Nat) :
    sholds w (.sUntil p (.conj q (.neg (.sSince a b)))) k ↔
      sholds w (disj
        (.conj (.neg b) (.conj (disj (.neg a) (.neg (.sSince a b))) (.sUntil (.conj p (.conj a (.neg b))) q)))
        (.sUntil p (.conj p (.conj (.neg a) (.conj (.neg b) (.sUntil (.conj p (.conj a (.neg b))) q)))))) k := by
  classical
  simp only [sholds_disj, sholds]
  constructor
  · rintro ⟨j, hkj, ⟨hqj, hns⟩, hp⟩
    by_cases hEx : ∃ r, k < r ∧ r < j ∧ ¬ sholds w a r
    · right
      obtain ⟨r, hkr, hrj, hnar, hmax⟩ := exists_max_in_interval hEx
      have hallA : ∀ i, r < i → i < j → sholds w a i := fun i hi1 hi2 =>
        Classical.byContradiction (fun hna => hmax i hi1 hi2 hna)
      have hnbr : ¬ sholds w b r := fun hbr => hns ⟨r, hrj, hbr, hallA⟩
      have hallNB : ∀ i, r < i → i < j → ¬ sholds w b i := fun i hi1 hi2 hbi =>
        hns ⟨i, hi2, hbi, fun u hu1 hu2 => hallA u (by omega) hu2⟩
      exact ⟨r, hkr, ⟨hp r hkr hrj, hnar, hnbr,
        ⟨j, hrj, hqj, fun i hi1 hi2 => ⟨hp i (by omega) hi2, hallA i hi1 hi2, hallNB i hi1 hi2⟩⟩⟩,
        fun i hi1 hi2 => hp i hi1 (by omega)⟩
    · left
      have hallA : ∀ i, k < i → i < j → sholds w a i := fun i hi1 hi2 =>
        Classical.byContradiction (fun hna => hEx ⟨i, hi1, hi2, hna⟩)
      have hnbk : ¬ sholds w b k := fun hbk => hns ⟨k, hkj, hbk, hallA⟩
      have hallNB : ∀ i, k < i → i < j → ¬ sholds w b i := fun i hi1 hi2 hbi =>
        hns ⟨i, hi2, hbi, fun u hu1 hu2 => hallA u (by omega) hu2⟩
      have hOr : ¬ sholds w a k ∨ ¬ ∃ m, m < k ∧ sholds w b m ∧ ∀ i, m < i → i < k → sholds w a i := by
        by_cases hak : sholds w a k
        · right
          rintro ⟨m, hmk, hbm, hma⟩
          apply hns
          refine ⟨m, by omega, hbm, fun i hi1 hi2 => ?_⟩
          by_cases hik : i < k
          · exact hma i hi1 hik
          · by_cases hieq : i = k
            · exact hieq ▸ hak
            · exact hallA i (by omega) hi2
        · exact Or.inl hak
      exact ⟨hnbk, hOr, ⟨j, hkj, hqj, fun i hi1 hi2 => ⟨hp i hi1 hi2, hallA i hi1 hi2, hallNB i hi1 hi2⟩⟩⟩
  · rintro (⟨hnbk, hOr, ⟨j, hkj, hqj, hpab⟩⟩ | ⟨r, hkr, ⟨hpr, hnar, hnbr, ⟨j, hrj, hqj, hpab⟩⟩, hp⟩)
    · refine ⟨j, hkj, ⟨hqj, ?_⟩, fun i hi1 hi2 => (hpab i hi1 hi2).1⟩
      rintro ⟨m, hmj, hbm, hma⟩
      by_cases hmk : k < m
      · exact (hpab m hmk hmj).2.2 hbm
      · by_cases hmeq : m = k
        · exact hnbk (hmeq ▸ hbm)
        · have hmlt : m < k := by omega
          rcases hOr with hnak | hnsk
          · exact hnak (hma k hmlt hkj)
          · exact hnsk ⟨m, hmlt, hbm, fun i hi1 hi2 => hma i hi1 (by omega)⟩
    · refine ⟨j, by omega, ⟨hqj, ?_⟩, fun i hi1 hi2 => ?_⟩
      · rintro ⟨m, hmj, hbm, hma⟩
        by_cases hmr : r < m
        · exact (hpab m hmr hmj).2.2 hbm
        · by_cases hmeq : m = r
          · exact hnbr (hmeq ▸ hbm)
          · exact hnar (hma r (by omega) hrj)
      · by_cases hir : i < r
        · exact hp i hi1 hir
        · by_cases hieq : i = r
          · exact hieq ▸ hpr
          · exact (hpab i (by omega) hi2).1

/-- Helper: under `b(k)`, `p U⁺ (q ∧ (a S⁺ b))` is independent of `(a S⁺ b)(k)`. -/
theorem elim_until_right_pos_at_b (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hbk : sholds w b k) :
    sholds w (.sUntil p (.conj q (.sSince a b))) k ↔
      sholds w (disj
        (.sUntil (.conj p a) q)
        (.sUntil p (.conj p (.conj b (.sUntil (.conj p a) q))))) k := by
  rw [elim_until_right_pos]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩)
    · exact Or.inr h1
    · exact Or.inl h2
    · exact Or.inl h3
  · rintro (h1 | h2)
    · exact Or.inr (Or.inl ⟨hbk, h1⟩)
    · exact Or.inl h2

/-- Helper: under `b(k)`, `p U⁺ (q ∧ ¬(a S⁺ b))` is independent of `(a S⁺ b)(k)`. -/
theorem elim_until_right_neg_at_b (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hbk : sholds w b k) :
    sholds w (.sUntil p (.conj q (.neg (.sSince a b)))) k ↔
      sholds w (.sUntil p (.conj p (.conj (.neg a) (.conj (.neg b) (.sUntil (.conj p (.conj a (.neg b))) q))))) k := by
  rw [elim_until_right_neg]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (⟨hnbk, _⟩ | h2)
    · exact (hnbk hbk).elim
    · exact h2
  · exact Or.inr

/-- Helper: under `¬a(k) ∧ ¬b(k)`, `p U⁺ (q ∧ (a S⁺ b))` is independent of `(a S⁺ b)(k)`. -/
theorem elim_until_right_pos_at_nab (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hnak : ¬ sholds w a k) (hnbk : ¬ sholds w b k) :
    sholds w (.sUntil p (.conj q (.sSince a b))) k ↔
      sholds w (.sUntil p (.conj p (.conj b (.sUntil (.conj p a) q)))) k := by
  rw [elim_until_right_pos]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (h1 | ⟨hbk, _⟩ | ⟨hak, _⟩)
    · exact h1
    · exact (hnbk hbk).elim
    · exact (hnak hak).elim
  · exact Or.inl

/-- Helper: under `¬a(k) ∧ ¬b(k)`, `p U⁺ (q ∧ ¬(a S⁺ b))` is independent of `(a S⁺ b)(k)`. -/
theorem elim_until_right_neg_at_nab (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hnak : ¬ sholds w a k) (hnbk : ¬ sholds w b k) :
    sholds w (.sUntil p (.conj q (.neg (.sSince a b)))) k ↔
      sholds w (disj
        (.sUntil (.conj p (.conj a (.neg b))) q)
        (.sUntil p (.conj p (.conj (.neg a) (.conj (.neg b) (.sUntil (.conj p (.conj a (.neg b))) q)))))) k := by
  rw [elim_until_right_neg]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (⟨_, _, h1⟩ | h2)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl ⟨hnbk, Or.inl hnak, h1⟩
    · exact Or.inr h2

/-- Identity 3 (Left Both Polarities, future): pull `ψ = a S⁺ b` out of the left of
    `((p_+ ∧ ψ) ∨ (p_- ∧ ¬ψ)) U⁺ q`. -/
theorem elim_until_left (w : Word) (pPos pNeg q a b : StrictLinear) (k : Nat) :
    let ψ := StrictLinear.sSince a b
    let P := disj (.conj pPos ψ) (.conj pNeg (.neg ψ))
    let c := disj b (.conj a ψ)
    let hb := StrictLinear.sUntil pPos (disj q (.conj pPos (.neg a)))
    let hnab := StrictLinear.sUntil pNeg (disj q (.conj pNeg b))
    let theta := StrictLinear.conj (imp (.conj (.neg a) (.neg b)) hnab) (imp b hb)
    sholds w (.sUntil P q) k ↔
      sholds w (.conj (.sUntil theta q) (.conj (imp c hb) (imp (.neg c) hnab))) k := by
  classical
  intro ψ P c hb hnab theta
  have hCheckPos : ∀ (r j : Nat), r < j →
      sholds w q j →
      (∀ i, r < i → i < j → sholds w P i) →
      sholds w c r →
      sholds w hb r := by
    intro r j hrj hqj hP hcr
    have hPsiOfAllA : ∀ u, r < u → (∀ v, r < v → v < u → sholds w a v) → sholds w ψ u := by
      intro u hru hallA
      rcases (sholds_disj w b (.conj a ψ) r).mp hcr with hbr | ⟨har, ⟨m, hmr, hbm, hma⟩⟩
      · exact ⟨r, hru, hbr, hallA⟩
      · refine ⟨m, by omega, hbm, fun v hv1 hv2 => ?_⟩
        by_cases hvr : v < r
        · exact hma v hv1 hvr
        · by_cases hveq : v = r
          · exact hveq ▸ har
          · exact hallA v (by omega) hv2
    by_cases hEx : ∃ u, r < u ∧ u < j ∧ ¬ sholds w a u
    · obtain ⟨m, hrm, hmj, hnam, hmin⟩ := exists_min_in_interval hEx
      have hallA : ∀ v, r < v → v < m → sholds w a v := fun v hv1 hv2 =>
        Classical.byContradiction (fun hna => hmin v hv1 hv2 hna)
      have hpPosAt : ∀ u, r < u → u ≤ m → sholds w pPos u := by
        intro u hru hum
        have hPsiU : sholds w ψ u := hPsiOfAllA u hru (fun v hv1 hv2 => hallA v hv1 (by omega))
        rcases (sholds_disj ..).mp (hP u hru (by omega)) with ⟨hp, _⟩ | ⟨_, hnp⟩
        · exact hp
        · exact (hnp hPsiU).elim
      exact ⟨m, hrm, (sholds_disj ..).mpr (Or.inr ⟨hpPosAt m hrm (Nat.le_refl _), hnam⟩),
        fun u hu1 hu2 => hpPosAt u hu1 (Nat.le_of_lt hu2)⟩
    · have hallA : ∀ v, r < v → v < j → sholds w a v := fun v hv1 hv2 =>
        Classical.byContradiction (fun hna => hEx ⟨v, hv1, hv2, hna⟩)
      refine ⟨j, hrj, (sholds_disj ..).mpr (Or.inl hqj), fun u hu1 hu2 => ?_⟩
      have hPsiU : sholds w ψ u := hPsiOfAllA u hu1 (fun v hv1 hv2 => hallA v hv1 (by omega))
      rcases (sholds_disj ..).mp (hP u hu1 hu2) with ⟨hp, _⟩ | ⟨_, hnp⟩
      · exact hp
      · exact (hnp hPsiU).elim
  have hCheckNeg : ∀ (r j : Nat), r < j →
      sholds w q j →
      (∀ i, r < i → i < j → sholds w P i) →
      ¬ sholds w c r →
      sholds w hnab r := by
    intro r j hrj hqj hP hncr
    have hNotPsiOfAllNB : ∀ u, r < u → (∀ v, r < v → v < u → ¬ sholds w b v) → ¬ sholds w ψ u := by
      intro u hru hallNB ⟨m, hmu, hbm, hma⟩
      by_cases hmr : r < m
      · exact hallNB m hmr hmu hbm
      · by_cases hmeq : m = r
        · exact hncr ((sholds_disj ..).mpr (Or.inl (hmeq ▸ hbm)))
        · have hmlt : m < r := by omega
          exact hncr ((sholds_disj ..).mpr (Or.inr ⟨hma r hmlt hru,
            ⟨m, hmlt, hbm, fun v hv1 hv2 => hma v hv1 (by omega)⟩⟩))
    by_cases hEx : ∃ u, r < u ∧ u < j ∧ sholds w b u
    · obtain ⟨m, hrm, hmj, hbm, hmin⟩ := exists_min_in_interval hEx
      have hallNB : ∀ v, r < v → v < m → ¬ sholds w b v := fun v hv1 hv2 =>
        hmin v hv1 hv2
      have hpNegAt : ∀ u, r < u → u ≤ m → sholds w pNeg u := by
        intro u hru hum
        have hnPsiU : ¬ sholds w ψ u := hNotPsiOfAllNB u hru (fun v hv1 hv2 => hallNB v hv1 (by omega))
        rcases (sholds_disj ..).mp (hP u hru (by omega)) with ⟨_, hpu⟩ | ⟨hp, _⟩
        · exact (hnPsiU hpu).elim
        · exact hp
      exact ⟨m, hrm, (sholds_disj ..).mpr (Or.inr ⟨hpNegAt m hrm (Nat.le_refl _), hbm⟩),
        fun u hu1 hu2 => hpNegAt u hu1 (Nat.le_of_lt hu2)⟩
    · have hallNB : ∀ v, r < v → v < j → ¬ sholds w b v := fun v hv1 hv2 hbv =>
        hEx ⟨v, hv1, hv2, hbv⟩
      refine ⟨j, hrj, (sholds_disj ..).mpr (Or.inl hqj), fun u hu1 hu2 => ?_⟩
      have hnPsiU : ¬ sholds w ψ u := hNotPsiOfAllNB u hu1 (fun v hv1 hv2 => hallNB v hv1 (by omega))
      rcases (sholds_disj ..).mp (hP u hu1 hu2) with ⟨_, hpu⟩ | ⟨hp, _⟩
      · exact (hnPsiU hpu).elim
      · exact hp
  constructor
  · rintro ⟨j, hkj, hqj, hP⟩
    refine ⟨⟨j, hkj, hqj, fun r hkr hrj => ?_⟩, ?_, ?_⟩
    · refine ⟨(sholds_imp ..).mpr (fun ⟨hnar, hnbr⟩ => ?_), (sholds_imp ..).mpr (fun hbr => ?_)⟩
      · apply hCheckNeg r j hrj hqj (fun i hi1 hi2 => hP i (by omega) hi2)
        intro hcr
        rcases (sholds_disj ..).mp hcr with hbr | ⟨har, _⟩
        · exact hnbr hbr
        · exact hnar har
      · apply hCheckPos r j hrj hqj (fun i hi1 hi2 => hP i (by omega) hi2)
        exact (sholds_disj ..).mpr (Or.inl hbr)
    · exact (sholds_imp ..).mpr (fun hck => hCheckPos k j hkj hqj hP hck)
    · exact (sholds_imp ..).mpr (fun hnck => hCheckNeg k j hkj hqj hP hnck)
  · rintro ⟨⟨j, hkj, hqj, hTheta⟩, hPosK, hNegK⟩
    -- Take the least j0 > k with q(j0).
    have hExQ : ∃ x, k < x ∧ x < j + 1 ∧ sholds w q x := ⟨j, hkj, by omega, hqj⟩
    obtain ⟨j0, hkj0, hj0le, hqj0, hminQ⟩ := exists_min_in_interval hExQ
    have hTheta0 : ∀ r, k < r → r < j0 → sholds w theta r := fun r hr1 hr2 =>
      hTheta r hr1 (by omega)
    refine ⟨j0, hkj0, hqj0, fun i hki hij0 => ?_⟩
    by_cases hPsiI : sholds w ψ i
    · apply (sholds_disj ..).mpr; left
      refine ⟨?_, hPsiI⟩
      obtain ⟨m0, hm0i, hbm0, hma0⟩ := hPsiI
      have hFromHb : ∀ r, k ≤ r → r < i → (∀ u, r < u → u < i → sholds w a u) →
          sholds w hb r → sholds w pPos i := by
        intro r hkr hri hallA ⟨m, hrm, hEnd, hpPos⟩
        by_cases hmi : m < i
        · rcases (sholds_disj ..).mp hEnd with hqm | ⟨_, hnam⟩
          · exact (hminQ m (by omega) (by omega) hqm).elim
          · exact (hnam (hallA m hrm hmi)).elim
        · by_cases hmeq : m = i
          · subst hmeq
            rcases (sholds_disj ..).mp hEnd with hqi | ⟨hp, _⟩
            · exact (hminQ m hki hij0 hqi).elim
            · exact hp
          · exact hpPos i hri (by omega)
      by_cases hm0k : k < m0
      · have hTh := (sholds_imp ..).mp (hTheta0 m0 hm0k (by omega)).2 hbm0
        exact hFromHb m0 (by omega) hm0i hma0 hTh
      · have hck : sholds w c k := by
          apply (sholds_disj ..).mpr
          by_cases hm0eq : m0 = k
          · exact Or.inl (hm0eq ▸ hbm0)
          · have hm0lt : m0 < k := by omega
            exact Or.inr ⟨hma0 k hm0lt hki, ⟨m0, hm0lt, hbm0, fun u hu1 hu2 => hma0 u hu1 (by omega)⟩⟩
        exact hFromHb k (Nat.le_refl _) hki (fun u hu1 hu2 => hma0 u (by omega) hu2) ((sholds_imp ..).mp hPosK hck)
    · apply (sholds_disj ..).mpr; right
      refine ⟨?_, hPsiI⟩
      have hFromHnab : ∀ r, k ≤ r → r < i → (∀ u, r < u → u < i → ¬ sholds w b u) →
          sholds w hnab r → sholds w pNeg i := by
        intro r hkr hri hallNB ⟨m, hrm, hEnd, hpNeg⟩
        by_cases hmi : m < i
        · rcases (sholds_disj ..).mp hEnd with hqm | ⟨_, hbm⟩
          · exact (hminQ m (by omega) (by omega) hqm).elim
          · exact (hallNB m hrm hmi hbm).elim
        · by_cases hmeq : m = i
          · subst hmeq
            rcases (sholds_disj ..).mp hEnd with hqi | ⟨hp, _⟩
            · exact (hminQ m hki hij0 hqi).elim
            · exact hp
          · exact hpNeg i hri (by omega)
      by_cases hExNA : ∃ r, k < r ∧ r < i ∧ ¬ sholds w a r
      · obtain ⟨r, hkr, hri, hnar, hmax⟩ := exists_max_in_interval hExNA
        have hallA : ∀ u, r < u → u < i → sholds w a u := fun u hu1 hu2 =>
          Classical.byContradiction (fun hna => hmax u hu1 hu2 hna)
        have hnbr : ¬ sholds w b r := fun hbr => hPsiI ⟨r, hri, hbr, hallA⟩
        have hallNB : ∀ u, r < u → u < i → ¬ sholds w b u := fun u hu1 hu2 hbu =>
          hPsiI ⟨u, hu2, hbu, fun v hv1 hv2 => hallA v (by omega) hv2⟩
        have hTh := (sholds_imp ..).mp (hTheta0 r hkr (by omega)).1 ⟨hnar, hnbr⟩
        exact hFromHnab r (by omega) hri hallNB hTh
      · have hallA : ∀ u, k < u → u < i → sholds w a u := fun u hu1 hu2 =>
          Classical.byContradiction (fun hna => hExNA ⟨u, hu1, hu2, hna⟩)
        have hallNB : ∀ u, k < u → u < i → ¬ sholds w b u := fun u hu1 hu2 hbu =>
          hPsiI ⟨u, hu2, hbu, fun v hv1 hv2 => hallA v (by omega) hv2⟩
        have hnck : ¬ sholds w c k := by
          intro hck
          rcases (sholds_disj ..).mp hck with hbk | ⟨hak, ⟨m, hmk, hbm, hma⟩⟩
          · exact hPsiI ⟨k, hki, hbk, hallA⟩
          · apply hPsiI
            refine ⟨m, by omega, hbm, fun u hu1 hu2 => ?_⟩
            by_cases huk : u < k
            · exact hma u hu1 huk
            · by_cases hueq : u = k
              · exact hueq ▸ hak
              · exact hallA u (by omega) hu2
        exact hFromHnab k (Nat.le_refl _) hki hallNB ((sholds_imp ..).mp hNegK hnck)

/-! #### Past Mirror Identities (4, 5, 6): pulling `a U⁺ b` out of `sSince` -/

/-- Identity 4 (Right Positive, past mirror): pull `a U⁺ b` out of `p S⁺ (q ∧ (a U⁺ b))`. -/
theorem elim_since_right_pos (w : Word) (p q a b : StrictLinear) (k : Nat) :
    sholds w (.sSince p (.conj q (.sUntil a b))) k ↔
      sholds w (disj
        (.sSince p (.conj p (.conj b (.sSince (.conj p a) q))))
        (disj
          (.conj b (.sSince (.conj p a) q))
          (.conj a (.conj (.sUntil a b) (.sSince (.conj p a) q))))) k := by
  simp only [sholds_disj, sholds]
  constructor
  · rintro ⟨j, hjk, ⟨hqj, ⟨m, hjm, hbm, hma⟩⟩, hp⟩
    by_cases hmk : m < k
    · left
      refine ⟨m, hmk, ⟨hp m hjm hmk, hbm, ⟨j, hjm, hqj, fun i hi1 hi2 =>
        ⟨hp i hi1 (by omega), hma i hi1 hi2⟩⟩⟩, fun i hi1 hi2 => hp i (by omega) hi2⟩
    · by_cases hmeq : m = k
      · right; left
        subst hmeq
        exact ⟨hbm, ⟨j, hjk, hqj, fun i hi1 hi2 => ⟨hp i hi1 hi2, hma i hi1 hi2⟩⟩⟩
      · right; right
        have hklt : k < m := by omega
        exact ⟨hma k hjk hklt, ⟨m, hklt, hbm, fun i hi1 hi2 => hma i (by omega) hi2⟩,
          ⟨j, hjk, hqj, fun i hi1 hi2 => ⟨hp i hi1 hi2, hma i hi1 (by omega)⟩⟩⟩
  · rintro (⟨m, hmk, ⟨hpm, hbm, ⟨j, hjm, hqj, hpa⟩⟩, hp⟩ |
      ⟨hbk, ⟨j, hjk, hqj, hpa⟩⟩ |
      ⟨hak, ⟨m, hkm, hbm, hma⟩, ⟨j, hjk, hqj, hpa⟩⟩)
    · refine ⟨j, by omega, ⟨hqj, ⟨m, hjm, hbm, fun i hi1 hi2 => (hpa i hi1 hi2).2⟩⟩, fun i hi1 hi2 => ?_⟩
      by_cases him : i < m
      · exact (hpa i hi1 him).1
      · by_cases hieq : i = m
        · exact hieq ▸ hpm
        · exact hp i (by omega) hi2
    · exact ⟨j, hjk, ⟨hqj, ⟨k, hjk, hbk, fun i hi1 hi2 => (hpa i hi1 hi2).2⟩⟩,
        fun i hi1 hi2 => (hpa i hi1 hi2).1⟩
    · refine ⟨j, hjk, ⟨hqj, ⟨m, by omega, hbm, fun i hi1 hi2 => ?_⟩⟩,
        fun i hi1 hi2 => (hpa i hi1 hi2).1⟩
      by_cases hik : i < k
      · exact (hpa i hi1 hik).2
      · by_cases hieq : i = k
        · exact hieq ▸ hak
        · exact hma i (by omega) hi2

/-- Identity 5 (Right Negative, past mirror): pull `¬(a U⁺ b)` out of `p S⁺ (q ∧ ¬(a U⁺ b))`. -/
theorem elim_since_right_neg (w : Word) (p q a b : StrictLinear) (k : Nat) :
    sholds w (.sSince p (.conj q (.neg (.sUntil a b)))) k ↔
      sholds w (disj
        (.conj (.neg b) (.conj (disj (.neg a) (.neg (.sUntil a b))) (.sSince (.conj p (.conj a (.neg b))) q)))
        (.sSince p (.conj p (.conj (.neg a) (.conj (.neg b) (.sSince (.conj p (.conj a (.neg b))) q)))))) k := by
  classical
  simp only [sholds_disj, sholds]
  constructor
  · rintro ⟨j, hjk, ⟨hqj, hnu⟩, hp⟩
    by_cases hEx : ∃ r, j < r ∧ r < k ∧ ¬ sholds w a r
    · right
      obtain ⟨r, hjr, hrk, hnar, hmin⟩ := exists_min_in_interval hEx
      have hallA : ∀ i, j < i → i < r → sholds w a i := fun i hi1 hi2 =>
        Classical.byContradiction (fun hna => hmin i hi1 hi2 hna)
      have hnbr : ¬ sholds w b r := fun hbr => hnu ⟨r, hjr, hbr, hallA⟩
      have hallNB : ∀ i, j < i → i < r → ¬ sholds w b i := fun i hi1 hi2 hbi =>
        hnu ⟨i, hi1, hbi, fun u hu1 hu2 => hallA u hu1 (by omega)⟩
      exact ⟨r, hrk, ⟨hp r hjr hrk, hnar, hnbr,
        ⟨j, hjr, hqj, fun i hi1 hi2 => ⟨hp i hi1 (by omega), hallA i hi1 hi2, hallNB i hi1 hi2⟩⟩⟩,
        fun i hi1 hi2 => hp i (by omega) hi2⟩
    · left
      have hallA : ∀ i, j < i → i < k → sholds w a i := fun i hi1 hi2 =>
        Classical.byContradiction (fun hna => hEx ⟨i, hi1, hi2, hna⟩)
      have hnbk : ¬ sholds w b k := fun hbk => hnu ⟨k, hjk, hbk, hallA⟩
      have hallNB : ∀ i, j < i → i < k → ¬ sholds w b i := fun i hi1 hi2 hbi =>
        hnu ⟨i, hi1, hbi, fun u hu1 hu2 => hallA u hu1 (by omega)⟩
      have hOr : ¬ sholds w a k ∨ ¬ ∃ m, k < m ∧ sholds w b m ∧ ∀ i, k < i → i < m → sholds w a i := by
        by_cases hak : sholds w a k
        · right
          rintro ⟨m, hkm, hbm, hma⟩
          apply hnu
          refine ⟨m, by omega, hbm, fun i hi1 hi2 => ?_⟩
          by_cases hik : i < k
          · exact hallA i hi1 hik
          · by_cases hieq : i = k
            · exact hieq ▸ hak
            · exact hma i (by omega) hi2
        · exact Or.inl hak
      exact ⟨hnbk, hOr, ⟨j, hjk, hqj, fun i hi1 hi2 => ⟨hp i hi1 hi2, hallA i hi1 hi2, hallNB i hi1 hi2⟩⟩⟩
  · rintro (⟨hnbk, hOr, ⟨j, hjk, hqj, hpab⟩⟩ | ⟨r, hrk, ⟨hpr, hnar, hnbr, ⟨j, hjr, hqj, hpab⟩⟩, hp⟩)
    · refine ⟨j, hjk, ⟨hqj, ?_⟩, fun i hi1 hi2 => (hpab i hi1 hi2).1⟩
      rintro ⟨m, hjm, hbm, hma⟩
      by_cases hmk : m < k
      · exact (hpab m hjm hmk).2.2 hbm
      · by_cases hmeq : m = k
        · exact hnbk (hmeq ▸ hbm)
        · have hklt : k < m := by omega
          rcases hOr with hnak | hnuk
          · exact hnak (hma k hjk hklt)
          · exact hnuk ⟨m, hklt, hbm, fun i hi1 hi2 => hma i (by omega) hi2⟩
    · refine ⟨j, by omega, ⟨hqj, ?_⟩, fun i hi1 hi2 => ?_⟩
      · rintro ⟨m, hjm, hbm, hma⟩
        by_cases hmr : m < r
        · exact (hpab m hjm hmr).2.2 hbm
        · by_cases hmeq : m = r
          · exact hnbr (hmeq ▸ hbm)
          · exact hnar (hma r hjr (by omega))
      · by_cases hir : i < r
        · exact (hpab i hi1 hir).1
        · by_cases hieq : i = r
          · exact hieq ▸ hpr
          · exact hp i (by omega) hi2

theorem elim_since_right_pos_at_b (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hbk : sholds w b k) :
    sholds w (.sSince p (.conj q (.sUntil a b))) k ↔
      sholds w (disj
        (.sSince (.conj p a) q)
        (.sSince p (.conj p (.conj b (.sSince (.conj p a) q))))) k := by
  rw [elim_since_right_pos]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩)
    · exact Or.inr h1
    · exact Or.inl h2
    · exact Or.inl h3
  · rintro (h1 | h2)
    · exact Or.inr (Or.inl ⟨hbk, h1⟩)
    · exact Or.inl h2

theorem elim_since_right_neg_at_b (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hbk : sholds w b k) :
    sholds w (.sSince p (.conj q (.neg (.sUntil a b)))) k ↔
      sholds w (.sSince p (.conj p (.conj (.neg a) (.conj (.neg b) (.sSince (.conj p (.conj a (.neg b))) q))))) k := by
  rw [elim_since_right_neg]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (⟨hnbk, _⟩ | h2)
    · exact (hnbk hbk).elim
    · exact h2
  · exact Or.inr

theorem elim_since_right_pos_at_nab (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hnak : ¬ sholds w a k) (hnbk : ¬ sholds w b k) :
    sholds w (.sSince p (.conj q (.sUntil a b))) k ↔
      sholds w (.sSince p (.conj p (.conj b (.sSince (.conj p a) q)))) k := by
  rw [elim_since_right_pos]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (h1 | ⟨hbk, _⟩ | ⟨hak, _⟩)
    · exact h1
    · exact (hnbk hbk).elim
    · exact (hnak hak).elim
  · exact Or.inl

theorem elim_since_right_neg_at_nab (w : Word) (p q a b : StrictLinear) (k : Nat)
    (hnak : ¬ sholds w a k) (hnbk : ¬ sholds w b k) :
    sholds w (.sSince p (.conj q (.neg (.sUntil a b)))) k ↔
      sholds w (disj
        (.sSince (.conj p (.conj a (.neg b))) q)
        (.sSince p (.conj p (.conj (.neg a) (.conj (.neg b) (.sSince (.conj p (.conj a (.neg b))) q)))))) k := by
  rw [elim_since_right_neg]
  simp only [sholds_disj, sholds]
  constructor
  · rintro (⟨_, _, h1⟩ | h2)
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h1 | h2)
    · exact Or.inl ⟨hnbk, Or.inl hnak, h1⟩
    · exact Or.inr h2

/-- Identity 6 (Left Both Polarities, past mirror): pull `ψ = a U⁺ b` out of
    `((p_+ ∧ ψ) ∨ (p_- ∧ ¬ψ)) S⁺ q`. -/
theorem elim_since_left (w : Word) (pPos pNeg q a b : StrictLinear) (k : Nat) :
    let ψ := StrictLinear.sUntil a b
    let P := disj (.conj pPos ψ) (.conj pNeg (.neg ψ))
    let d := disj b (.conj a ψ)
    let hb := StrictLinear.sSince pPos (disj q (.conj pPos (.neg a)))
    let hnab := StrictLinear.sSince pNeg (disj q (.conj pNeg b))
    let xi := StrictLinear.conj (imp (.conj (.neg a) (.neg b)) hnab) (imp b hb)
    sholds w (.sSince P q) k ↔
      sholds w (.conj (.sSince xi q) (.conj (imp d hb) (imp (.neg d) hnab))) k := by
  classical
  intro ψ P d hb hnab xi
  have hCheckPos : ∀ (j r : Nat), j < r →
      sholds w q j →
      (∀ i, j < i → i < r → sholds w P i) →
      sholds w d r →
      sholds w hb r := by
    intro j r hjr hqj hP hdr
    have hPsiOfAllA : ∀ u, u < r → (∀ v, u < v → v < r → sholds w a v) → sholds w ψ u := by
      intro u hur hallA
      rcases (sholds_disj w b (.conj a ψ) r).mp hdr with hbr | ⟨har, ⟨m, hrm, hbm, hma⟩⟩
      · exact ⟨r, hur, hbr, hallA⟩
      · refine ⟨m, by omega, hbm, fun v hv1 hv2 => ?_⟩
        by_cases hvr : v < r
        · exact hallA v hv1 hvr
        · by_cases hveq : v = r
          · exact hveq ▸ har
          · exact hma v (by omega) hv2
    by_cases hEx : ∃ u, j < u ∧ u < r ∧ ¬ sholds w a u
    · obtain ⟨m, hjm, hmr, hnam, hmax⟩ := exists_max_in_interval hEx
      have hallA : ∀ v, m < v → v < r → sholds w a v := fun v hv1 hv2 =>
        Classical.byContradiction (fun hna => hmax v hv1 hv2 hna)
      have hpPosAt : ∀ u, m ≤ u → u < r → sholds w pPos u := by
        intro u hmu hur
        have hPsiU : sholds w ψ u := hPsiOfAllA u hur (fun v hv1 hv2 => hallA v (by omega) hv2)
        rcases (sholds_disj ..).mp (hP u (by omega) hur) with ⟨hp, _⟩ | ⟨_, hnp⟩
        · exact hp
        · exact (hnp hPsiU).elim
      exact ⟨m, hmr, (sholds_disj ..).mpr (Or.inr ⟨hpPosAt m (Nat.le_refl _) hmr, hnam⟩),
        fun u hu1 hu2 => hpPosAt u (Nat.le_of_lt hu1) hu2⟩
    · have hallA : ∀ v, j < v → v < r → sholds w a v := fun v hv1 hv2 =>
        Classical.byContradiction (fun hna => hEx ⟨v, hv1, hv2, hna⟩)
      refine ⟨j, hjr, (sholds_disj ..).mpr (Or.inl hqj), fun u hu1 hu2 => ?_⟩
      have hPsiU : sholds w ψ u := hPsiOfAllA u hu2 (fun v hv1 hv2 => hallA v (by omega) hv2)
      rcases (sholds_disj ..).mp (hP u hu1 hu2) with ⟨hp, _⟩ | ⟨_, hnp⟩
      · exact hp
      · exact (hnp hPsiU).elim
  have hCheckNeg : ∀ (j r : Nat), j < r →
      sholds w q j →
      (∀ i, j < i → i < r → sholds w P i) →
      ¬ sholds w d r →
      sholds w hnab r := by
    intro j r hjr hqj hP hndr
    have hNotPsiOfAllNB : ∀ u, u < r → (∀ v, u < v → v < r → ¬ sholds w b v) → ¬ sholds w ψ u := by
      intro u hur hallNB ⟨m, hum, hbm, hma⟩
      by_cases hmr : m < r
      · exact hallNB m hum hmr hbm
      · by_cases hmeq : m = r
        · exact hndr ((sholds_disj ..).mpr (Or.inl (hmeq ▸ hbm)))
        · have hrlt : r < m := by omega
          exact hndr ((sholds_disj ..).mpr (Or.inr ⟨hma r hur hrlt,
            ⟨m, hrlt, hbm, fun v hv1 hv2 => hma v (by omega) hv2⟩⟩))
    by_cases hEx : ∃ u, j < u ∧ u < r ∧ sholds w b u
    · obtain ⟨m, hjm, hmr, hbm, hmax⟩ := exists_max_in_interval hEx
      have hallNB : ∀ v, m < v → v < r → ¬ sholds w b v := fun v hv1 hv2 =>
        hmax v hv1 hv2
      have hpNegAt : ∀ u, m ≤ u → u < r → sholds w pNeg u := by
        intro u hmu hur
        have hnPsiU : ¬ sholds w ψ u := hNotPsiOfAllNB u hur (fun v hv1 hv2 => hallNB v (by omega) hv2)
        rcases (sholds_disj ..).mp (hP u (by omega) hur) with ⟨_, hpu⟩ | ⟨hp, _⟩
        · exact (hnPsiU hpu).elim
        · exact hp
      exact ⟨m, hmr, (sholds_disj ..).mpr (Or.inr ⟨hpNegAt m (Nat.le_refl _) hmr, hbm⟩),
        fun u hu1 hu2 => hpNegAt u (Nat.le_of_lt hu1) hu2⟩
    · have hallNB : ∀ v, j < v → v < r → ¬ sholds w b v := fun v hv1 hv2 hbv =>
        hEx ⟨v, hv1, hv2, hbv⟩
      refine ⟨j, hjr, (sholds_disj ..).mpr (Or.inl hqj), fun u hu1 hu2 => ?_⟩
      have hnPsiU : ¬ sholds w ψ u := hNotPsiOfAllNB u hu2 (fun v hv1 hv2 => hallNB v (by omega) hv2)
      rcases (sholds_disj ..).mp (hP u hu1 hu2) with ⟨_, hpu⟩ | ⟨hp, _⟩
      · exact (hnPsiU hpu).elim
      · exact hp
  constructor
  · rintro ⟨j, hjk, hqj, hP⟩
    refine ⟨⟨j, hjk, hqj, fun r hjr hrk => ?_⟩, ?_, ?_⟩
    · refine ⟨(sholds_imp ..).mpr (fun ⟨hnar, hnbr⟩ => ?_), (sholds_imp ..).mpr (fun hbr => ?_)⟩
      · apply hCheckNeg j r hjr hqj (fun i hi1 hi2 => hP i hi1 (by omega))
        intro hdr
        rcases (sholds_disj ..).mp hdr with hbr | ⟨har, _⟩
        · exact hnbr hbr
        · exact hnar har
      · apply hCheckPos j r hjr hqj (fun i hi1 hi2 => hP i hi1 (by omega))
        exact (sholds_disj ..).mpr (Or.inl hbr)
    · exact (sholds_imp ..).mpr (fun hdk => hCheckPos j k hjk hqj hP hdk)
    · exact (sholds_imp ..).mpr (fun hndk => hCheckNeg j k hjk hqj hP hndk)
  · rintro ⟨⟨j, hjk, hqj, hXi⟩, hPosK, hNegK⟩
    -- Take the greatest j0 < k with q(j0).
    have hExQ : ∃ x, j < x + 1 ∧ x + 1 < k + 1 ∧ sholds w q x := ⟨j, by omega, by omega, hqj⟩
    -- Use exists_max_in_interval on (0, k+1) via x+1:
    have hExQ' : ∃ y, 0 < y ∧ y < k + 1 ∧ sholds w q (y - 1) := ⟨j + 1, by omega, by omega, by simpa using hqj⟩
    obtain ⟨y0, hy01, hy02, hqy0, hmaxQ⟩ := exists_max_in_interval hExQ'
    let j0 := y0 - 1
    have hj0k : j0 < k := by omega
    have hqj0 : sholds w q j0 := hqy0
    have hmaxQ' : ∀ x, j0 < x → x < k → ¬ sholds w q x := by
      intro x hx1 hx2 hqx
      exact hmaxQ (x + 1) (by omega) (by omega) (by simpa using hqx)
    have hjle : j ≤ j0 := Classical.byContradiction (fun hlt => hmaxQ' j (by omega) hjk hqj)
    have hXi0 : ∀ r, j0 < r → r < k → sholds w xi r := fun r hr1 hr2 =>
      hXi r (by omega) hr2
    refine ⟨j0, hj0k, hqj0, fun i hj0i hik => ?_⟩
    by_cases hPsiI : sholds w ψ i
    · apply (sholds_disj ..).mpr; left
      refine ⟨?_, hPsiI⟩
      obtain ⟨m0, him0, hbm0, hma0⟩ := hPsiI
      have hFromHb : ∀ r, r ≤ k → i < r → (∀ u, i < u → u < r → sholds w a u) →
          sholds w hb r → sholds w pPos i := by
        intro r hrk hir hallA ⟨m, hmr, hEnd, hpPos⟩
        by_cases him : i < m
        · rcases (sholds_disj ..).mp hEnd with hqm | ⟨_, hnam⟩
          · exact (hmaxQ' m (by omega) (by omega) hqm).elim
          · exact (hnam (hallA m him hmr)).elim
        · by_cases hmeq : m = i
          · subst hmeq
            rcases (sholds_disj ..).mp hEnd with hqi | ⟨hp, _⟩
            · exact (hmaxQ' m hj0i hik hqi).elim
            · exact hp
          · exact hpPos i (by omega) hir
      by_cases hm0k : m0 < k
      · have hX := (sholds_imp ..).mp (hXi0 m0 (by omega) hm0k).2 hbm0
        exact hFromHb m0 (by omega) him0 hma0 hX
      · have hdk : sholds w d k := by
          apply (sholds_disj ..).mpr
          by_cases hm0eq : m0 = k
          · exact Or.inl (hm0eq ▸ hbm0)
          · have hklt : k < m0 := by omega
            exact Or.inr ⟨hma0 k hik hklt, ⟨m0, hklt, hbm0, fun u hu1 hu2 => hma0 u (by omega) hu2⟩⟩
        exact hFromHb k (Nat.le_refl _) hik (fun u hu1 hu2 => hma0 u hu1 (by omega)) ((sholds_imp ..).mp hPosK hdk)
    · apply (sholds_disj ..).mpr; right
      refine ⟨?_, hPsiI⟩
      have hFromHnab : ∀ r, r ≤ k → i < r → (∀ u, i < u → u < r → ¬ sholds w b u) →
          sholds w hnab r → sholds w pNeg i := by
        intro r hrk hir hallNB ⟨m, hmr, hEnd, hpNeg⟩
        by_cases him : i < m
        · rcases (sholds_disj ..).mp hEnd with hqm | ⟨_, hbm⟩
          · exact (hmaxQ' m (by omega) (by omega) hqm).elim
          · exact (hallNB m him hmr hbm).elim
        · by_cases hmeq : m = i
          · subst hmeq
            rcases (sholds_disj ..).mp hEnd with hqi | ⟨hp, _⟩
            · exact (hmaxQ' m hj0i hik hqi).elim
            · exact hp
          · exact hpNeg i (by omega) hir
      by_cases hExNA : ∃ r, i < r ∧ r < k ∧ ¬ sholds w a r
      · obtain ⟨r, hir, hrk, hnar, hmin⟩ := exists_min_in_interval hExNA
        have hallA : ∀ u, i < u → u < r → sholds w a u := fun u hu1 hu2 =>
          Classical.byContradiction (fun hna => hmin u hu1 hu2 hna)
        have hnbr : ¬ sholds w b r := fun hbr => hPsiI ⟨r, hir, hbr, hallA⟩
        have hallNB : ∀ u, i < u → u < r → ¬ sholds w b u := fun u hu1 hu2 hbu =>
          hPsiI ⟨u, hu1, hbu, fun v hv1 hv2 => hallA v hv1 (by omega)⟩
        have hX := (sholds_imp ..).mp (hXi0 r (by omega) hrk).1 ⟨hnar, hnbr⟩
        exact hFromHnab r (by omega) hir hallNB hX
      · have hallA : ∀ u, i < u → u < k → sholds w a u := fun u hu1 hu2 =>
          Classical.byContradiction (fun hna => hExNA ⟨u, hu1, hu2, hna⟩)
        have hallNB : ∀ u, i < u → u < k → ¬ sholds w b u := fun u hu1 hu2 hbu =>
          hPsiI ⟨u, hu1, hbu, fun v hv1 hv2 => hallA v hv1 (by omega)⟩
        have hndk : ¬ sholds w d k := by
          intro hdk
          rcases (sholds_disj ..).mp hdk with hbk | ⟨hak, ⟨m, hkm, hbm, hma⟩⟩
          · exact hPsiI ⟨k, hik, hbk, hallA⟩
          · apply hPsiI
            refine ⟨m, by omega, hbm, fun u hu1 hu2 => ?_⟩
            by_cases huk : u < k
            · exact hallA u hu1 huk
            · by_cases hueq : u = k
              · exact hueq ▸ hak
              · exact hma u (by omega) hu2
        exact hFromHnab k (Nat.le_refl _) hik hallNB ((sholds_imp ..).mp hNegK hndk)

/-! ### 4. Subformula pools and Shannon expansion for separation recursion -/

/-- All `sSince` subformulas appearing anywhere in `f`. -/
def sinceSubs : StrictLinear → List StrictLinear
  | .atom _ | .bot => []
  | .neg a => sinceSubs a
  | .conj a b | .sUntil a b => sinceSubs a ++ sinceSubs b
  | .sSince a b => .sSince a b :: (sinceSubs a ++ sinceSubs b)

/-- All `sUntil` subformulas appearing anywhere in `f`. -/
def untilSubs : StrictLinear → List StrictLinear
  | .atom _ | .bot => []
  | .neg a => untilSubs a
  | .conj a b | .sSince a b => untilSubs a ++ untilSubs b
  | .sUntil a b => .sUntil a b :: (untilSubs a ++ untilSubs b)

theorem pureFutureS_of_sinceSubs_nil {f : StrictLinear} (h : sinceSubs f = []) : PureFutureS f := by
  induction f with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg a ih => exact .neg (ih h)
  | conj a b ia ib =>
    simp only [sinceSubs, List.append_eq_nil_iff] at h
    exact .conj (ia h.1) (ib h.2)
  | sUntil a b ia ib =>
    simp only [sinceSubs, List.append_eq_nil_iff] at h
    exact .sUntil (ia h.1) (ib h.2)
  | sSince a b _ _ => simp [sinceSubs] at h

theorem purePastS_of_untilSubs_nil {f : StrictLinear} (h : untilSubs f = []) : PurePastS f := by
  induction f with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg a ih => exact .neg (ih h)
  | conj a b ia ib =>
    simp only [untilSubs, List.append_eq_nil_iff] at h
    exact .conj (ia h.1) (ib h.2)
  | sUntil a b _ _ => simp [untilSubs] at h
  | sSince a b ia ib =>
    simp only [untilSubs, List.append_eq_nil_iff] at h
    exact .sSince (ia h.1) (ib h.2)

theorem sinceSubs_of_pureFutureS {f : StrictLinear} (h : PureFutureS f) : sinceSubs f = [] := by
  induction h with
  | atom | bot => rfl
  | neg _ ih => exact ih
  | conj _ _ ia ib => simp [sinceSubs, ia, ib]
  | sUntil _ _ ia ib => simp [sinceSubs, ia, ib]

theorem untilSubs_of_purePastS {f : StrictLinear} (h : PurePastS f) : untilSubs f = [] := by
  induction h with
  | atom | bot => rfl
  | neg _ ih => exact ih
  | conj _ _ ia ib => simp [untilSubs, ia, ib]
  | sSince _ _ ia ib => simp [untilSubs, ia, ib]

theorem sinceSubs_mem_isSince {f χ : StrictLinear} (h : χ ∈ sinceSubs f) :
    ∃ a b, χ = .sSince a b := by
  induction f with
  | atom | bot => simp [sinceSubs] at h
  | neg a ih => exact ih h
  | conj a b ia ib | sUntil a b ia ib =>
    simp only [sinceSubs, List.mem_append] at h
    exact h.elim ia ib
  | sSince a b ia ib =>
    simp only [sinceSubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h1 | h2
    · exact ⟨a, b, rfl⟩
    · exact ia h1
    · exact ib h2

theorem untilSubs_mem_isUntil {f χ : StrictLinear} (h : χ ∈ untilSubs f) :
    ∃ a b, χ = .sUntil a b := by
  induction f with
  | atom | bot => simp [untilSubs] at h
  | neg a ih => exact ih h
  | conj a b ia ib | sSince a b ia ib =>
    simp only [untilSubs, List.mem_append] at h
    exact h.elim ia ib
  | sUntil a b ia ib =>
    simp only [untilSubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h1 | h2
    · exact ⟨a, b, rfl⟩
    · exact ia h1
    · exact ib h2

theorem sinceSubs_size_le {f χ : StrictLinear} (h : χ ∈ sinceSubs f) : χ.size ≤ f.size := by
  induction f with
  | atom | bot => simp [sinceSubs] at h
  | neg a ih => have := ih h; simp [size]; omega
  | conj a b ia ib | sUntil a b ia ib =>
    simp only [sinceSubs, List.mem_append] at h
    rcases h with h | h
    · have := ia h; simp [size]; omega
    · have := ib h; simp [size]; omega
  | sSince a b ia ib =>
    simp only [sinceSubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Nat.le_refl _
    · have := ia h; simp [size]; omega
    · have := ib h; simp [size]; omega

theorem untilSubs_size_le {f χ : StrictLinear} (h : χ ∈ untilSubs f) : χ.size ≤ f.size := by
  induction f with
  | atom | bot => simp [untilSubs] at h
  | neg a ih => have := ih h; simp [size]; omega
  | conj a b ia ib | sSince a b ia ib =>
    simp only [untilSubs, List.mem_append] at h
    rcases h with h | h
    · have := ia h; simp [size]; omega
    · have := ib h; simp [size]; omega
  | sUntil a b ia ib =>
    simp only [untilSubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact Nat.le_refl _
    · have := ia h; simp [size]; omega
    · have := ib h; simp [size]; omega

theorem sinceSubs_of_separated_purePast {f χ : StrictLinear} (hs : SeparatedS f) (h : χ ∈ sinceSubs f) :
    PurePastS χ := by
  induction hs with
  | fut hf => rw [sinceSubs_of_pureFutureS hf] at h; cases h
  | past hp =>
    induction hp with
    | atom | bot => simp [sinceSubs] at h
    | neg _ ih => exact ih h
    | conj _ _ ia ib =>
      simp only [sinceSubs, List.mem_append] at h
      exact h.elim ia ib
    | @sSince a b ha hb ia ib =>
      simp only [sinceSubs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h1 | h2
      · exact .sSince ha hb
      · exact ia h1
      · exact ib h2
  | neg _ ih => exact ih h
  | conj _ _ ia ib =>
    simp only [sinceSubs, List.mem_append] at h
    exact h.elim ia ib

theorem untilSubs_of_separated_pureFuture {f χ : StrictLinear} (hs : SeparatedS f) (h : χ ∈ untilSubs f) :
    PureFutureS χ := by
  induction hs with
  | past hp => rw [untilSubs_of_purePastS hp] at h; cases h
  | fut hf =>
    induction hf with
    | atom | bot => simp [untilSubs] at h
    | neg _ ih => exact ih h
    | conj _ _ ia ib =>
      simp only [untilSubs, List.mem_append] at h
      exact h.elim ia ib
    | @sUntil a b ha hb ia ib =>
      simp only [untilSubs, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h1 | h2
      · exact .sUntil ha hb
      · exact ia h1
      · exact ib h2
  | neg _ ih => exact ih h
  | conj _ _ ia ib =>
    simp only [untilSubs, List.mem_append] at h
    exact h.elim ia ib

theorem sinceSubs_atomsIn {P : Nat → Prop} {f χ : StrictLinear} (ha : AtomsIn P f) (h : χ ∈ sinceSubs f) :
    AtomsIn P χ := by
  induction f with
  | atom | bot => simp [sinceSubs] at h
  | neg a ih => exact ih ha h
  | conj a b ia ib | sUntil a b ia ib =>
    simp only [sinceSubs, List.mem_append] at h
    exact h.elim (ia ha.1) (ib ha.2)
  | sSince a b ia ib =>
    simp only [sinceSubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h1 | h2
    · exact ha
    · exact ia ha.1 h1
    · exact ib ha.2 h2

theorem untilSubs_atomsIn {P : Nat → Prop} {f χ : StrictLinear} (ha : AtomsIn P f) (h : χ ∈ untilSubs f) :
    AtomsIn P χ := by
  induction f with
  | atom | bot => simp [untilSubs] at h
  | neg a ih => exact ih ha h
  | conj a b ia ib | sSince a b ia ib =>
    simp only [untilSubs, List.mem_append] at h
    exact h.elim (ia ha.1) (ib ha.2)
  | sUntil a b ia ib =>
    simp only [untilSubs, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h1 | h2
    · exact ha
    · exact ia ha.1 h1
    · exact ib ha.2 h2

theorem sinceSubs_trans {f χ τ : StrictLinear} (h1 : χ ∈ sinceSubs f) (h2 : τ ∈ sinceSubs χ) :
    τ ∈ sinceSubs f := by
  induction f with
  | atom | bot => simp [sinceSubs] at h1
  | neg a ih => exact ih h1
  | conj a b ia ib | sUntil a b ia ib =>
    simp only [sinceSubs, List.mem_append] at h1 ⊢
    exact h1.elim (fun h => Or.inl (ia h)) (fun h => Or.inr (ib h))
  | sSince a b ia ib =>
    simp only [sinceSubs, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h | h
    · simpa [sinceSubs] using h2
    · exact Or.inr (Or.inl (ia h))
    · exact Or.inr (Or.inr (ib h))

theorem untilSubs_trans {f χ τ : StrictLinear} (h1 : χ ∈ untilSubs f) (h2 : τ ∈ untilSubs χ) :
    τ ∈ untilSubs f := by
  induction f with
  | atom | bot => simp [untilSubs] at h1
  | neg a ih => exact ih h1
  | conj a b ia ib | sSince a b ia ib =>
    simp only [untilSubs, List.mem_append] at h1 ⊢
    exact h1.elim (fun h => Or.inl (ia h)) (fun h => Or.inr (ib h))
  | sUntil a b ia ib =>
    simp only [untilSubs, List.mem_cons, List.mem_append] at h1 ⊢
    rcases h1 with rfl | h | h
    · simpa [untilSubs] using h2
    · exact Or.inr (Or.inl (ia h))
    · exact Or.inr (Or.inr (ib h))

/-- Boolean-level replacement of a formula `ψ` with `rep` (never descends inside `sUntil` or `sSince`). -/
def substBool (ψ rep : StrictLinear) : StrictLinear → StrictLinear
  | .atom p => if .atom p = ψ then rep else .atom p
  | .bot => if .bot = ψ then rep else .bot
  | .neg a => if .neg a = ψ then rep else .neg (substBool ψ rep a)
  | .conj a b => if .conj a b = ψ then rep else .conj (substBool ψ rep a) (substBool ψ rep b)
  | .sUntil a b => if .sUntil a b = ψ then rep else .sUntil a b
  | .sSince a b => if .sSince a b = ψ then rep else .sSince a b

theorem substBool_sholds_true (ψ : StrictLinear) (w : Word) (k : Nat) (hψ : sholds w ψ k) (f : StrictLinear) :
    sholds w (substBool ψ top f) k ↔ sholds w f k := by
  induction f with
  | atom p =>
    unfold substBool
    split
    · subst ψ; simp [hψ]
    · rfl
  | bot =>
    unfold substBool
    split
    · subst ψ; simp [hψ]
    · rfl
  | neg a ih =>
    unfold substBool
    split
    · subst ψ; simp [hψ]
    · exact not_congr ih
  | conj a b ia ib =>
    unfold substBool
    split
    · subst ψ; simp [hψ]
    · exact and_congr ia ib
  | sUntil a b _ _ =>
    unfold substBool
    split
    · subst ψ; simp [hψ]
    · rfl
  | sSince a b _ _ =>
    unfold substBool
    split
    · subst ψ; simp [hψ]
    · rfl

theorem substBool_sholds_false (ψ : StrictLinear) (w : Word) (k : Nat) (hψ : ¬ sholds w ψ k) (f : StrictLinear) :
    sholds w (substBool ψ .bot f) k ↔ sholds w f k := by
  induction f with
  | atom p =>
    unfold substBool
    split
    · subst ψ; exact ⟨False.elim, fun h => hψ h⟩
    · rfl
  | bot =>
    unfold substBool
    split
    · subst ψ; exact ⟨False.elim, fun h => hψ h⟩
    · rfl
  | neg a ih =>
    unfold substBool
    split
    · subst ψ; exact ⟨False.elim, fun h => hψ h⟩
    · exact not_congr ih
  | conj a b ia ib =>
    unfold substBool
    split
    · subst ψ; exact ⟨False.elim, fun h => hψ h⟩
    · exact and_congr ia ib
  | sUntil a b _ _ =>
    unfold substBool
    split
    · subst ψ; exact ⟨False.elim, fun h => hψ h⟩
    · rfl
  | sSince a b _ _ =>
    unfold substBool
    split
    · subst ψ; exact ⟨False.elim, fun h => hψ h⟩
    · rfl

theorem shannon_equiv (ψ f : StrictLinear) (w : Word) (k : Nat) :
    sholds w f k ↔
      sholds w (disj (.conj (substBool ψ top f) ψ) (.conj (substBool ψ .bot f) (.neg ψ))) k := by
  simp only [sholds_disj, sholds]
  by_cases hψ : sholds w ψ k
  · simp [hψ, substBool_sholds_true ψ w k hψ f]
  · simp [hψ, substBool_sholds_false ψ w k hψ f]

theorem substBool_separated {ψ rep f : StrictLinear} (hrep : SeparatedS rep) (hf : SeparatedS f) :
    SeparatedS (substBool ψ rep f) := by
  induction f with
  | atom p => unfold substBool; split; exact hrep; exact hf
  | bot => unfold substBool; split; exact hrep; exact hf
  | neg a ih =>
    unfold substBool
    split
    · exact hrep
    · cases hf with
      | fut h => cases h with | neg ha => exact .neg (ih (.fut ha))
      | past h => cases h with | neg ha => exact .neg (ih (.past ha))
      | neg ha => exact .neg (ih ha)
  | conj a b ia ib =>
    unfold substBool
    split
    · exact hrep
    · cases hf with
      | fut h => cases h with | conj ha hb => exact .conj (ia (.fut ha)) (ib (.fut hb))
      | past h => cases h with | conj ha hb => exact .conj (ia (.past ha)) (ib (.past hb))
      | conj ha hb => exact .conj (ia ha) (ib hb)
  | sUntil a b _ _ => unfold substBool; split; exact hrep; exact hf
  | sSince a b _ _ => unfold substBool; split; exact hrep; exact hf

theorem substBool_atomsIn {P : Nat → Prop} {ψ rep f : StrictLinear}
    (hrep : AtomsIn P rep) (hf : AtomsIn P f) : AtomsIn P (substBool ψ rep f) := by
  induction f with
  | atom p => unfold substBool; split; exact hrep; exact hf
  | bot => unfold substBool; split; exact hrep; exact hf
  | neg a ih => unfold substBool; split; exact hrep; exact ih hf
  | conj a b ia ib => unfold substBool; split; exact hrep; exact ⟨ia hf.1, ib hf.2⟩
  | sUntil a b _ _ => unfold substBool; split; exact hrep; exact hf
  | sSince a b _ _ => unfold substBool; split; exact hrep; exact hf

theorem substBool_sinceSubs_sub {ψ rep f : StrictLinear} (hrep : sinceSubs rep = [])
    (hMax : ∀ χ ∈ sinceSubs f, χ.size ≤ ψ.size) (hf : SeparatedS f) :
    ∀ χ ∈ sinceSubs (substBool ψ rep f), χ ∈ sinceSubs f ∧ χ ≠ ψ := by
  induction f with
  | atom p =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · intro χ hχ; simp [sinceSubs] at hχ
  | bot =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · intro χ hχ; simp [sinceSubs] at hχ
  | neg a ih =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · have ha : SeparatedS a := by
        cases hf with
        | fut h => cases h with | neg h' => exact .fut h'
        | past h => cases h with | neg h' => exact .past h'
        | neg h => exact h
      exact ih hMax ha
  | conj a b ia ib =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · have hab : SeparatedS a ∧ SeparatedS b := by
        cases hf with
        | fut h => cases h with | conj h1 h2 => exact ⟨.fut h1, .fut h2⟩
        | past h => cases h with | conj h1 h2 => exact ⟨.past h1, .past h2⟩
        | conj h1 h2 => exact ⟨h1, h2⟩
      intro χ hχ
      simp only [sinceSubs, List.mem_append] at hχ ⊢
      rcases hχ with h1 | h2
      · have r := ia (fun c hc => hMax c (List.mem_append_left _ hc)) hab.1 χ h1
        exact ⟨Or.inl r.1, r.2⟩
      · have r := ib (fun c hc => hMax c (List.mem_append_right _ hc)) hab.2 χ h2
        exact ⟨Or.inr r.1, r.2⟩
  | sUntil a b _ _ =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · have hEmpty : sinceSubs (.sUntil a b) = [] := by
        cases hf with
        | fut h => exact sinceSubs_of_pureFutureS h
        | past h => cases h
      intro χ hχ; rw [hEmpty] at hχ; cases hχ
  | sSince a b _ _ =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · rename_i hne
      intro χ hχ
      refine ⟨hχ, ?_⟩
      intro hEq
      subst hEq
      simp only [sinceSubs, List.mem_cons, List.mem_append] at hχ
      rcases hχ with hEq | h1 | h2
      · exact hne hEq.symm
      · have h1le := sinceSubs_size_le h1
        have hself := hMax (.sSince a b) (by simp [sinceSubs])
        simp [size] at hself; omega
      · have h2le := sinceSubs_size_le h2
        have hself := hMax (.sSince a b) (by simp [sinceSubs])
        simp [size] at hself; omega

theorem substBool_untilSubs_sub {ψ rep f : StrictLinear} (hrep : untilSubs rep = [])
    (hMax : ∀ χ ∈ untilSubs f, χ.size ≤ ψ.size) (hf : SeparatedS f) :
    ∀ χ ∈ untilSubs (substBool ψ rep f), χ ∈ untilSubs f ∧ χ ≠ ψ := by
  induction f with
  | atom p =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · intro χ hχ; simp [untilSubs] at hχ
  | bot =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · intro χ hχ; simp [untilSubs] at hχ
  | neg a ih =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · have ha : SeparatedS a := by
        cases hf with
        | fut h => cases h with | neg h' => exact .fut h'
        | past h => cases h with | neg h' => exact .past h'
        | neg h => exact h
      exact ih hMax ha
  | conj a b ia ib =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · have hab : SeparatedS a ∧ SeparatedS b := by
        cases hf with
        | fut h => cases h with | conj h1 h2 => exact ⟨.fut h1, .fut h2⟩
        | past h => cases h with | conj h1 h2 => exact ⟨.past h1, .past h2⟩
        | conj h1 h2 => exact ⟨h1, h2⟩
      intro χ hχ
      simp only [untilSubs, List.mem_append] at hχ ⊢
      rcases hχ with h1 | h2
      · have r := ia (fun c hc => hMax c (List.mem_append_left _ hc)) hab.1 χ h1
        exact ⟨Or.inl r.1, r.2⟩
      · have r := ib (fun c hc => hMax c (List.mem_append_right _ hc)) hab.2 χ h2
        exact ⟨Or.inr r.1, r.2⟩
  | sSince a b _ _ =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · have hEmpty : untilSubs (.sSince a b) = [] := by
        cases hf with
        | past h => exact untilSubs_of_purePastS h
        | fut h => cases h
      intro χ hχ; rw [hEmpty] at hχ; cases hχ
  | sUntil a b _ _ =>
    unfold substBool; split
    · intro χ hχ; rw [hrep] at hχ; cases hχ
    · rename_i hne
      intro χ hχ
      refine ⟨hχ, ?_⟩
      intro hEq
      subst hEq
      simp only [untilSubs, List.mem_cons, List.mem_append] at hχ
      rcases hχ with hEq | h1 | h2
      · exact hne hEq.symm
      · have h1le := untilSubs_size_le h1
        have hself := hMax (.sUntil a b) (by simp [untilSubs])
        simp [size] at hself; omega
      · have h2le := untilSubs_size_le h2
        have hself := hMax (.sUntil a b) (by simp [untilSubs])
        simp [size] at hself; omega

/-- Pick an element of maximum `size` in a nonempty list of `StrictLinear` formulas. -/
private def maxBySize : (L : List StrictLinear) → L ≠ [] → StrictLinear
  | [x], _ => x
  | x :: y :: rest, _ =>
    let m := maxBySize (y :: rest) (by simp)
    if m.size ≤ x.size then x else m

private theorem maxBySize_mem : ∀ (L : List StrictLinear) (h : L ≠ []), maxBySize L h ∈ L
  | [x], _ => by simp [maxBySize]
  | x :: y :: rest, _ => by
    dsimp only [maxBySize]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (maxBySize_mem (y :: rest) (by simp))

private theorem maxBySize_ge : ∀ (L : List StrictLinear) (h : L ≠ []) (z : StrictLinear),
    z ∈ L → z.size ≤ (maxBySize L h).size
  | [x], _, z, hz => by
    simp only [List.mem_singleton] at hz
    subst hz; exact Nat.le_refl _
  | x :: y :: rest, _, z, hz => by
    dsimp only [maxBySize]
    have ih := maxBySize_ge (y :: rest) (by simp)
    split
    · rename_i hle
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih z hrest) hle
    · rename_i hgt
      rcases List.mem_cons.mp hz with rfl | hrest
      · omega
      · exact ih z hrest

private theorem filter_ne_length_lt {L : List StrictLinear} {x : StrictLinear} (hx : x ∈ L) :
    (L.filter (fun z => decide (z ≠ x))).length < L.length := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hax : a = x
    · have hFalse : decide (a ≠ x) = false := decide_eq_false (fun h => h hax)
      rw [hFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := List.length_filter_le (fun z => decide (z ≠ x)) t
      omega
    · have hTrue : decide (a ≠ x) = true := decide_eq_true hax
      rw [hTrue]; simp only [↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact (hax rfl).elim
      · have := ih ht; omega

/-! ### 5. Inductive Separation of `p U⁺ q` and `p S⁺ q` -/

/-- A valid finite pool of `PurePastS` `sSince`-formulas closed under `sinceSubs`. -/
private structure PastPool (P : Nat → Prop) where
  elems : List StrictLinear
  isSince : ∀ χ ∈ elems, ∃ a b, χ = .sSince a b
  isPast : ∀ χ ∈ elems, PurePastS χ
  atomsOk : ∀ χ ∈ elems, AtomsIn P χ
  closed : ∀ χ ∈ elems, ∀ τ ∈ sinceSubs χ, τ ∈ elems

/-- A valid finite pool of `PureFutureS` `sUntil`-formulas closed under `untilSubs`. -/
private structure FuturePool (P : Nat → Prop) where
  elems : List StrictLinear
  isUntil : ∀ χ ∈ elems, ∃ a b, χ = .sUntil a b
  isFuture : ∀ χ ∈ elems, PureFutureS χ
  atomsOk : ∀ χ ∈ elems, AtomsIn P χ
  closed : ∀ χ ∈ elems, ∀ τ ∈ untilSubs χ, τ ∈ elems

/-- Given a `PastPool` `S`, any `p U⁺ q` with `p, q` separated and `sinceSubs ⊆ S.elems`
    is equivalent to a `SeparatedS` formula with `sinceSubs ⊆ S.elems` and `AtomsIn P`. -/
private theorem sep_until_pool {P : Nat → Prop} :
    ∀ (k : Nat) (S : PastPool P), S.elems.length ≤ k →
      ∀ (p q : StrictLinear),
        SeparatedS p → SeparatedS q →
        AtomsIn P p → AtomsIn P q →
        (∀ χ ∈ sinceSubs p, χ ∈ S.elems) →
        (∀ χ ∈ sinceSubs q, χ ∈ S.elems) →
        ∃ g : StrictLinear,
          SeparatedS g ∧ AtomsIn P g ∧
          (∀ χ ∈ sinceSubs g, χ ∈ S.elems) ∧
          (∀ w t, sholds w (.sUntil p q) t ↔ sholds w g t)
  | 0, S, hLen, p, q, _, _, hAp, hAq, hSp, hSq => by
    have hNil : S.elems = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
    have hSp0 : sinceSubs p = [] := by
      cases hp : sinceSubs p with
      | nil => rfl
      | cons x xs => have := hSp x (by simp [hp]); rw [hNil] at this; cases this
    have hSq0 : sinceSubs q = [] := by
      cases hq : sinceSubs q with
      | nil => rfl
      | cons x xs => have := hSq x (by simp [hq]); rw [hNil] at this; cases this
    exact ⟨.sUntil p q, .fut (.sUntil (pureFutureS_of_sinceSubs_nil hSp0) (pureFutureS_of_sinceSubs_nil hSq0)),
      ⟨hAp, hAq⟩, fun χ hχ => by simp [sinceSubs, hSp0, hSq0] at hχ, fun _ _ => Iff.rfl⟩
  | k + 1, S, hLen, p, q, hpS, hqS, hAp, hAq, hSp, hSq => by
    by_cases hEmpty : S.elems = []
    · exact sep_until_pool 0 S (by simp [hEmpty]) p q hpS hqS hAp hAq hSp hSq
    · let ψ := maxBySize S.elems hEmpty
      have hψMem : ψ ∈ S.elems := maxBySize_mem S.elems hEmpty
      have hψMax : ∀ χ ∈ S.elems, χ.size ≤ ψ.size := maxBySize_ge S.elems hEmpty
      obtain ⟨a, b, hψEq⟩ := S.isSince ψ hψMem
      have hψPast : PurePastS ψ := S.isPast ψ hψMem
      have hψAtoms : AtomsIn P ψ := S.atomsOk ψ hψMem
      have habPast : PurePastS a ∧ PurePastS b := by rw [hψEq] at hψPast; cases hψPast; exact ⟨‹_›, ‹_›⟩
      have habAtoms : AtomsIn P a ∧ AtomsIn P b := by rw [hψEq] at hψAtoms; exact hψAtoms
      let S' : PastPool P :=
        { elems := S.elems.filter (fun z => decide (z ≠ ψ))
          isSince := fun χ hχ => S.isSince χ (List.mem_filter.mp hχ).1
          isPast := fun χ hχ => S.isPast χ (List.mem_filter.mp hχ).1
          atomsOk := fun χ hχ => S.atomsOk χ (List.mem_filter.mp hχ).1
          closed := fun χ hχ τ hτ => by
            have hχIn := (List.mem_filter.mp hχ).1
            have hχNe : χ ≠ ψ := of_decide_eq_true (List.mem_filter.mp hχ).2
            have hτIn := S.closed χ hχIn τ hτ
            apply List.mem_filter.mpr
            refine ⟨hτIn, decide_eq_true (fun hEq => ?_)⟩
            subst hEq
            obtain ⟨ca, cb, hχEq⟩ := S.isSince χ hχIn
            rw [hχEq] at hτ
            simp only [sinceSubs, List.mem_cons, List.mem_append] at hτ
            rcases hτ with h1 | h2 | h3
            · exact hχNe (hχEq.trans h1.symm)
            · have := sinceSubs_size_le h2
              have hχle := hψMax χ hχIn
              rw [hχEq] at hχle; simp [size] at hχle; omega
            · have := sinceSubs_size_le h3
              have hχle := hψMax χ hχIn
              rw [hχEq] at hχle; simp [size] at hχle; omega }
      have hLen' : S'.elems.length ≤ k := by
        have hlt := filter_ne_length_lt hψMem
        dsimp only [S']
        omega
      have hSubS' : ∀ χ ∈ S'.elems, χ ∈ S.elems := fun χ hχ => (List.mem_filter.mp hχ).1
      have hSa : ∀ χ ∈ sinceSubs a, χ ∈ S'.elems := by
        intro χ hχ
        have hχIn : χ ∈ S.elems := S.closed ψ hψMem χ (by rw [hψEq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
        apply List.mem_filter.mpr
        refine ⟨hχIn, decide_eq_true (fun hEq => ?_)⟩
        have h1 := sinceSubs_size_le hχ
        rw [hEq, hψEq] at h1; simp [size] at h1; omega
      have hSb : ∀ χ ∈ sinceSubs b, χ ∈ S'.elems := by
        intro χ hχ
        have hχIn : χ ∈ S.elems := S.closed ψ hψMem χ (by rw [hψEq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
        apply List.mem_filter.mpr
        refine ⟨hχIn, decide_eq_true (fun hEq => ?_)⟩
        have h1 := sinceSubs_size_le hχ
        rw [hEq, hψEq] at h1; simp [size] at h1; omega
      -- Helper to call IH on S'
      have ih : ∀ u v, SeparatedS u → SeparatedS v → AtomsIn P u → AtomsIn P v →
          (∀ χ ∈ sinceSubs u, χ ∈ S'.elems) → (∀ χ ∈ sinceSubs v, χ ∈ S'.elems) →
          ∃ g, SeparatedS g ∧ AtomsIn P g ∧ (∀ χ ∈ sinceSubs g, χ ∈ S'.elems) ∧
            (∀ w t, sholds w (.sUntil u v) t ↔ sholds w g t) :=
        sep_until_pool k S' hLen'
      -- Shannon components of p and q with respect to ψ (all in S'!)
      let pPos := substBool ψ top p
      let pNeg := substBool ψ .bot p
      let qPos := substBool ψ top q
      let qNeg := substBool ψ .bot q
      have hpPosS : SeparatedS pPos := substBool_separated .top hpS
      have hpNegS : SeparatedS pNeg := substBool_separated (.fut .bot) hpS
      have hqPosS : SeparatedS qPos := substBool_separated .top hqS
      have hqNegS : SeparatedS qNeg := substBool_separated (.fut .bot) hqS
      have hpPosA : AtomsIn P pPos := substBool_atomsIn .top hAp
      have hpNegA : AtomsIn P pNeg := substBool_atomsIn trivial hAp
      have hqPosA : AtomsIn P qPos := substBool_atomsIn .top hAq
      have hqNegA : AtomsIn P qNeg := substBool_atomsIn trivial hAq
      have hpPosIn : ∀ χ ∈ sinceSubs pPos, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_sinceSubs_sub (by rfl) (fun c hc => hψMax c (hSp c hc)) hpS χ hχ
        exact List.mem_filter.mpr ⟨hSp χ r.1, decide_eq_true r.2⟩
      have hpNegIn : ∀ χ ∈ sinceSubs pNeg, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_sinceSubs_sub (by rfl) (fun c hc => hψMax c (hSp c hc)) hpS χ hχ
        exact List.mem_filter.mpr ⟨hSp χ r.1, decide_eq_true r.2⟩
      have hqPosIn : ∀ χ ∈ sinceSubs qPos, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_sinceSubs_sub (by rfl) (fun c hc => hψMax c (hSq c hc)) hqS χ hχ
        exact List.mem_filter.mpr ⟨hSq χ r.1, decide_eq_true r.2⟩
      have hqNegIn : ∀ χ ∈ sinceSubs qNeg, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_sinceSubs_sub (by rfl) (fun c hc => hψMax c (hSq c hc)) hqS χ hχ
        exact List.mem_filter.mpr ⟨hSq χ r.1, decide_eq_true r.2⟩
      -- Helper: for any `u` in `S'`, separate `u U⁺ q` into a `SeparatedS` formula in `S`
      -- (using Identities 1 and 2 + IH on S'!), AND also separate the `b`-restricted and `¬a∧¬b`-restricted
      -- versions into `S'`!
      have sepRightInS : ∀ u, SeparatedS u → AtomsIn P u → (∀ χ ∈ sinceSubs u, χ ∈ S'.elems) →
          ∃ g, SeparatedS g ∧ AtomsIn P g ∧ (∀ χ ∈ sinceSubs g, χ ∈ S.elems) ∧
            (∀ w t, sholds w (.sUntil u q) t ↔ sholds w g t) := by
        intro u huS huA huIn
        -- 1. (u ∧ a) U⁺ qPos
        obtain ⟨g1, hg1S, hg1A, hg1In, hg1Eq⟩ := ih (.conj u a) qPos
          (.conj huS (.past habPast.1)) hqPosS ⟨huA, habAtoms.1⟩ hqPosA
          (fun χ hχ => (List.mem_append.mp hχ).elim (huIn χ) (hSa χ)) hqPosIn
        -- 2. u U⁺ (u ∧ b ∧ g1)
        obtain ⟨g2, hg2S, hg2A, hg2In, hg2Eq⟩ := ih u (.conj u (.conj b g1))
          huS (.conj huS (.conj (.past habPast.2) hg1S)) huA ⟨huA, habAtoms.2, hg1A⟩
          huIn (fun χ hχ => by
            simp only [sinceSubs, List.mem_append] at hχ
            rcases hχ with h | h | h
            · exact huIn χ h
            · exact hSb χ h
            · exact hg1In χ h)
        -- 3. (u ∧ a ∧ ¬b) U⁺ qNeg
        obtain ⟨g3, hg3S, hg3A, hg3In, hg3Eq⟩ := ih (.conj u (.conj a (.neg b))) qNeg
          (.conj huS (.conj (.past habPast.1) (.neg (.past habPast.2)))) hqNegS
          ⟨huA, habAtoms.1, habAtoms.2⟩ hqNegA
          (fun χ hχ => by
            simp only [sinceSubs, List.mem_append] at hχ
            rcases hχ with h | h | h
            · exact huIn χ h
            · exact hSa χ h
            · exact hSb χ h) hqNegIn
        -- 4. u U⁺ (u ∧ ¬a ∧ ¬b ∧ g3)
        obtain ⟨g4, hg4S, hg4A, hg4In, hg4Eq⟩ := ih u (.conj u (.conj (.neg a) (.conj (.neg b) g3)))
          huS (.conj huS (.conj (.neg (.past habPast.1)) (.conj (.neg (.past habPast.2)) hg3S)))
          huA ⟨huA, habAtoms.1, habAtoms.2, hg3A⟩ huIn (fun χ hχ => by
            simp only [sinceSubs, List.mem_append] at hχ
            rcases hχ with h | h | h | h
            · exact huIn χ h
            · exact hSa χ h
            · exact hSb χ h
            · exact hg3In χ h)
        let gPos := disj g2 (disj (.conj b g1) (.conj a (.conj ψ g1)))
        let gNeg := disj (.conj (.neg b) (.conj (disj (.neg a) (.neg ψ)) g3)) g4
        refine ⟨disj gPos gNeg,
          .disj (.disj hg2S (.disj (.conj (.past habPast.2) hg1S) (.conj (.past habPast.1) (.conj (.past hψPast) hg1S))))
                (.disj (.conj (.neg (.past habPast.2)) (.conj (.disj (.neg (.past habPast.1)) (.neg (.past hψPast))) hg3S)) hg4S),
          .disj (.disj hg2A (.disj ⟨habAtoms.2, hg1A⟩ ⟨habAtoms.1, hψAtoms, hg1A⟩))
                (.disj ⟨habAtoms.2, .disj habAtoms.1 hψAtoms, hg3A⟩ hg4A),
          fun χ hχ => by
            simp only [gPos, gNeg, disj, sinceSubs, List.mem_append, or_assoc] at hχ
            rcases hχ with h | h | h | h | h | h | h | h | h | h | h
            · exact hSubS' χ (hg2In χ h)
            · exact hSubS' χ (hSb χ h)
            · exact hSubS' χ (hg1In χ h)
            · exact hSubS' χ (hSa χ h)
            · exact S.closed ψ hψMem χ h
            · exact hSubS' χ (hg1In χ h)
            · exact hSubS' χ (hSb χ h)
            · exact hSubS' χ (hSa χ h)
            · exact S.closed ψ hψMem χ h
            · exact hSubS' χ (hg3In χ h)
            · exact hSubS' χ (hg4In χ h),
          fun w t => ?_⟩
        have hSplitQ : sholds w (.sUntil u q) t ↔
            sholds w (.sUntil u (.conj qPos ψ)) t ∨ sholds w (.sUntil u (.conj qNeg (.neg ψ))) t := by
          simp only [sholds]
          constructor
          · rintro ⟨j, htj, hqj, hu⟩
            rcases (sholds_disj ..).mp ((shannon_equiv ψ q w j).mp hqj) with h1 | h2
            · exact Or.inl ⟨j, htj, h1, hu⟩
            · exact Or.inr ⟨j, htj, h2, hu⟩
          · rintro (⟨j, htj, h1, hu⟩ | ⟨j, htj, h2, hu⟩)
            · exact ⟨j, htj, (shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inl h1)), hu⟩
            · exact ⟨j, htj, (shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inr h2)), hu⟩
        rw [hSplitQ, sholds_disj]
        apply or_congr
        · rw [hψEq, elim_until_right_pos]
          simp only [gPos, sholds_disj]
          have hCong2 : sholds w (.sUntil u (.conj u (.conj b (.sUntil (.conj u a) qPos)))) t ↔ sholds w g2 t := by
            rw [← hg2Eq]
            exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (hg1Eq w j))) Iff.rfl)
          rw [hCong2]
          apply or_congr Iff.rfl
          apply or_congr
          · exact and_congr Iff.rfl (hg1Eq w t)
          · exact and_congr Iff.rfl (and_congr (by rw [← hψEq]) (hg1Eq w t))
        · rw [hψEq, elim_until_right_neg]
          simp only [gNeg, sholds_disj]
          have hCong4 : sholds w (.sUntil u (.conj u (.conj (.neg a) (.conj (.neg b) (.sUntil (.conj u (.conj a (.neg b))) qNeg))))) t ↔ sholds w g4 t := by
            rw [← hg4Eq]
            exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hg3Eq w j)))) Iff.rfl)
          rw [hCong4]
          apply or_congr _ Iff.rfl
          exact and_congr Iff.rfl (and_congr (by simp only [sholds_disj, sholds, ← hψEq]) (hg3Eq w t))
      -- Build `H_b` (in S'!) equivalent to `pPos U⁺ (q ∨ (pPos ∧ ¬a))` whenever `b` holds
      obtain ⟨hb1, hhb1S, hhb1A, hhb1In, hhb1Eq⟩ := ih (.conj pPos a) qPos
        (.conj hpPosS (.past habPast.1)) hqPosS ⟨hpPosA, habAtoms.1⟩ hqPosA
        (fun χ hχ => (List.mem_append.mp hχ).elim (hpPosIn χ) (hSa χ)) hqPosIn
      obtain ⟨hb2, hhb2S, hhb2A, hhb2In, hhb2Eq⟩ := ih pPos (.conj pPos (.conj b hb1))
        hpPosS (.conj hpPosS (.conj (.past habPast.2) hhb1S)) hpPosA ⟨hpPosA, habAtoms.2, hhb1A⟩
        hpPosIn (fun χ hχ => by
          simp only [sinceSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpPosIn χ h
          · exact hSb χ h
          · exact hhb1In χ h)
      obtain ⟨hb3, hhb3S, hhb3A, hhb3In, hhb3Eq⟩ := ih (.conj pPos (.conj a (.neg b))) qNeg
        (.conj hpPosS (.conj (.past habPast.1) (.neg (.past habPast.2)))) hqNegS
        ⟨hpPosA, habAtoms.1, habAtoms.2⟩ hqNegA
        (fun χ hχ => by
          simp only [sinceSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpPosIn χ h
          · exact hSa χ h
          · exact hSb χ h) hqNegIn
      obtain ⟨hb4, hhb4S, hhb4A, hhb4In, hhb4Eq⟩ := ih pPos (.conj pPos (.conj (.neg a) (.conj (.neg b) hb3)))
        hpPosS (.conj hpPosS (.conj (.neg (.past habPast.1)) (.conj (.neg (.past habPast.2)) hhb3S)))
        hpPosA ⟨hpPosA, habAtoms.1, habAtoms.2, hhb3A⟩ hpPosIn (fun χ hχ => by
          simp only [sinceSubs, List.mem_append] at hχ
          rcases hχ with h | h | h | h
          · exact hpPosIn χ h
          · exact hSa χ h
          · exact hSb χ h
          · exact hhb3In χ h)
      obtain ⟨hb5, hhb5S, hhb5A, hhb5In, hhb5Eq⟩ := ih pPos (.conj pPos (.neg a))
        hpPosS (.conj hpPosS (.neg (.past habPast.1))) hpPosA ⟨hpPosA, habAtoms.1⟩
        hpPosIn (fun χ hχ => (List.mem_append.mp hχ).elim (hpPosIn χ) (hSa χ))
      let H_b := disj (disj hb1 hb2) (disj hb4 hb5)
      have hHbEq : ∀ w r, sholds w b r →
          (sholds w (.sUntil pPos (disj q (.conj pPos (.neg a)))) r ↔ sholds w H_b r) := by
        intro w r hbr
        have hSplit : sholds w (.sUntil pPos (disj q (.conj pPos (.neg a)))) r ↔
            sholds w (.sUntil pPos (.conj qPos ψ)) r ∨
            sholds w (.sUntil pPos (.conj qNeg (.neg ψ))) r ∨
            sholds w (.sUntil pPos (.conj pPos (.neg a))) r := by
          simp only [sholds_disj, sholds]
          constructor
          · rintro ⟨j, hrj, hqj | hpa, hp⟩
            · rcases (sholds_disj ..).mp ((shannon_equiv ψ q w j).mp hqj) with h1 | h2
              · exact Or.inl ⟨j, hrj, h1, hp⟩
              · exact Or.inr (Or.inl ⟨j, hrj, h2, hp⟩)
            · exact Or.inr (Or.inr ⟨j, hrj, hpa, hp⟩)
          · rintro (⟨j, hrj, h1, hp⟩ | ⟨j, hrj, h2, hp⟩ | ⟨j, hrj, hpa, hp⟩)
            · exact ⟨j, hrj, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inl h1))), hp⟩
            · exact ⟨j, hrj, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inr h2))), hp⟩
            · exact ⟨j, hrj, Or.inr hpa, hp⟩
        rw [hSplit, hψEq, elim_until_right_pos_at_b w pPos qPos a b r hbr,
          elim_until_right_neg_at_b w pPos qNeg a b r hbr]
        simp only [H_b, sholds_disj]
        have hCong2 : sholds w (.sUntil pPos (.conj pPos (.conj b (.sUntil (.conj pPos a) qPos)))) r ↔ sholds w hb2 r := by
          rw [← hhb2Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (hhb1Eq w j))) Iff.rfl)
        have hCong4 : sholds w (.sUntil pPos (.conj pPos (.conj (.neg a) (.conj (.neg b) (.sUntil (.conj pPos (.conj a (.neg b))) qNeg))))) r ↔ sholds w hb4 r := by
          rw [← hhb4Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hhb3Eq w j)))) Iff.rfl)
        rw [hhb1Eq, hCong2, hCong4, hhb5Eq]
      -- Build `H_nab` (in S'!) equivalent to `pNeg U⁺ (q ∨ (pNeg ∧ b))` whenever `¬a ∧ ¬b` holds
      obtain ⟨hn1, hhn1S, hhn1A, hhn1In, hhn1Eq⟩ := ih (.conj pNeg a) qPos
        (.conj hpNegS (.past habPast.1)) hqPosS ⟨hpNegA, habAtoms.1⟩ hqPosA
        (fun χ hχ => (List.mem_append.mp hχ).elim (hpNegIn χ) (hSa χ)) hqPosIn
      obtain ⟨hn2, hhn2S, hhn2A, hhn2In, hhn2Eq⟩ := ih pNeg (.conj pNeg (.conj b hn1))
        hpNegS (.conj hpNegS (.conj (.past habPast.2) hhn1S)) hpNegA ⟨hpNegA, habAtoms.2, hhn1A⟩
        hpNegIn (fun χ hχ => by
          simp only [sinceSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpNegIn χ h
          · exact hSb χ h
          · exact hhn1In χ h)
      obtain ⟨hn3, hhn3S, hhn3A, hhn3In, hhn3Eq⟩ := ih (.conj pNeg (.conj a (.neg b))) qNeg
        (.conj hpNegS (.conj (.past habPast.1) (.neg (.past habPast.2)))) hqNegS
        ⟨hpNegA, habAtoms.1, habAtoms.2⟩ hqNegA
        (fun χ hχ => by
          simp only [sinceSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpNegIn χ h
          · exact hSa χ h
          · exact hSb χ h) hqNegIn
      obtain ⟨hn4, hhn4S, hhn4A, hhn4In, hhn4Eq⟩ := ih pNeg (.conj pNeg (.conj (.neg a) (.conj (.neg b) hn3)))
        hpNegS (.conj hpNegS (.conj (.neg (.past habPast.1)) (.conj (.neg (.past habPast.2)) hhn3S)))
        hpNegA ⟨hpNegA, habAtoms.1, habAtoms.2, hhn3A⟩ hpNegIn (fun χ hχ => by
          simp only [sinceSubs, List.mem_append] at hχ
          rcases hχ with h | h | h | h
          · exact hpNegIn χ h
          · exact hSa χ h
          · exact hSb χ h
          · exact hhn3In χ h)
      obtain ⟨hn5, hhn5S, hhn5A, hhn5In, hhn5Eq⟩ := ih pNeg (.conj pNeg b)
        hpNegS (.conj hpNegS (.past habPast.2)) hpNegA ⟨hpNegA, habAtoms.2⟩
        hpNegIn (fun χ hχ => (List.mem_append.mp hχ).elim (hpNegIn χ) (hSb χ))
      let H_nab := disj hn2 (disj (disj hn3 hn4) hn5)
      have hHnabEq : ∀ w r, ¬ sholds w a r → ¬ sholds w b r →
          (sholds w (.sUntil pNeg (disj q (.conj pNeg b))) r ↔ sholds w H_nab r) := by
        intro w r hnar hnbr
        have hSplit : sholds w (.sUntil pNeg (disj q (.conj pNeg b))) r ↔
            sholds w (.sUntil pNeg (.conj qPos ψ)) r ∨
            sholds w (.sUntil pNeg (.conj qNeg (.neg ψ))) r ∨
            sholds w (.sUntil pNeg (.conj pNeg b)) r := by
          simp only [sholds_disj, sholds]
          constructor
          · rintro ⟨j, hrj, hqj | hpb, hp⟩
            · rcases (sholds_disj ..).mp ((shannon_equiv ψ q w j).mp hqj) with h1 | h2
              · exact Or.inl ⟨j, hrj, h1, hp⟩
              · exact Or.inr (Or.inl ⟨j, hrj, h2, hp⟩)
            · exact Or.inr (Or.inr ⟨j, hrj, hpb, hp⟩)
          · rintro (⟨j, hrj, h1, hp⟩ | ⟨j, hrj, h2, hp⟩ | ⟨j, hrj, hpb, hp⟩)
            · exact ⟨j, hrj, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inl h1))), hp⟩
            · exact ⟨j, hrj, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inr h2))), hp⟩
            · exact ⟨j, hrj, Or.inr hpb, hp⟩
        rw [hSplit, hψEq, elim_until_right_pos_at_nab w pNeg qPos a b r hnar hnbr,
          elim_until_right_neg_at_nab w pNeg qNeg a b r hnar hnbr]
        simp only [H_nab, sholds_disj]
        have hCong2 : sholds w (.sUntil pNeg (.conj pNeg (.conj b (.sUntil (.conj pNeg a) qPos)))) r ↔ sholds w hn2 r := by
          rw [← hhn2Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (hhn1Eq w j))) Iff.rfl)
        have hCong4 : sholds w (.sUntil pNeg (.conj pNeg (.conj (.neg a) (.conj (.neg b) (.sUntil (.conj pNeg (.conj a (.neg b))) qNeg))))) r ↔ sholds w hn4 r := by
          rw [← hhn4Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hhn3Eq w j)))) Iff.rfl)
        rw [hCong2, hhn3Eq, hCong4, hhn5Eq]
      -- Now form `Theta` (completely in `S'`!)
      let Theta := StrictLinear.conj (imp (.conj (.neg a) (.neg b)) H_nab) (imp b H_b)
      have hThetaS : SeparatedS Theta :=
        .conj (.imp (.conj (.neg (.past habPast.1)) (.neg (.past habPast.2)))
                (.disj hhn2S (.disj (.disj hhn3S hhn4S) hhn5S)))
              (.imp (.past habPast.2)
                (.disj (.disj hhb1S hhb2S) (.disj hhb4S hhb5S)))
      have hThetaA : AtomsIn P Theta :=
        ⟨.imp ⟨habAtoms.1, habAtoms.2⟩ (.disj hhn2A (.disj (.disj hhn3A hhn4A) hhn5A)),
         .imp habAtoms.2 (.disj (.disj hhb1A hhb2A) (.disj hhb4A hhb5A))⟩
      have hThetaIn : ∀ χ ∈ sinceSubs Theta, χ ∈ S'.elems := by
        intro χ hχ
        simp only [Theta, H_nab, H_b, imp, disj, sinceSubs, List.mem_append] at hχ
        rcases hχ with (((h | h) | (h | ((h | h) | h))) | (h | ((h | h) | (h | h))))
        · exact hSa χ h
        · exact hSb χ h
        · exact hhn2In χ h
        · exact hhn3In χ h
        · exact hhn4In χ h
        · exact hhn5In χ h
        · exact hSb χ h
        · exact hhb1In χ h
        · exact hhb2In χ h
        · exact hhb4In χ h
        · exact hhb5In χ h
      -- Separate the three `U⁺` goals using `sepRightInS`!
      obtain ⟨g0, hg0S, hg0A, hg0In, hg0Eq⟩ := sepRightInS Theta hThetaS hThetaA hThetaIn
      obtain ⟨gPosQ, hgPosQS, hgPosQA, hgPosQIn, hgPosQEq⟩ := sepRightInS pPos hpPosS hpPosA hpPosIn
      obtain ⟨gNegQ, hgNegQS, hgNegQA, hgNegQIn, hgNegQEq⟩ := sepRightInS pNeg hpNegS hpNegA hpNegIn
      let c := disj b (.conj a ψ)
      let res := StrictLinear.conj g0 (.conj (imp c (disj gPosQ hb5)) (imp (.neg c) (disj gNegQ hn5)))
      refine ⟨res,
        .conj hg0S (.conj (.imp (.disj (.past habPast.2) (.conj (.past habPast.1) (.past hψPast))) (.disj hgPosQS hhb5S))
                          (.imp (.neg (.disj (.past habPast.2) (.conj (.past habPast.1) (.past hψPast)))) (.disj hgNegQS hhn5S))),
        ⟨hg0A, .imp (.disj habAtoms.2 ⟨habAtoms.1, hψAtoms⟩) (.disj hgPosQA hhb5A),
               .imp (.disj habAtoms.2 ⟨habAtoms.1, hψAtoms⟩) (.disj hgNegQA hhn5A)⟩,
        fun χ hχ => by
          simp only [res, c, imp, disj, sinceSubs, List.mem_append] at hχ
          rcases hχ with (h | ((h | h | h) | (h | h)) | ((h | h | h) | (h | h)))
          · exact hg0In χ h
          · exact hSubS' χ (hSb χ h)
          · exact hSubS' χ (hSa χ h)
          · exact S.closed ψ hψMem χ h
          · exact hgPosQIn χ h
          · exact hSubS' χ (hhb5In χ h)
          · exact hSubS' χ (hSb χ h)
          · exact hSubS' χ (hSa χ h)
          · exact S.closed ψ hψMem χ h
          · exact hgNegQIn χ h
          · exact hSubS' χ (hhn5In χ h),
        fun w t => ?_⟩
      -- Prove semantic equivalence!
      have hPEq : sholds w (.sUntil p q) t ↔
          sholds w (.sUntil (disj (.conj pPos ψ) (.conj pNeg (.neg ψ))) q) t := by
        simp only [sholds]
        exact exists_congr (fun j => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' (fun i => imp_congr Iff.rfl (imp_congr Iff.rfl (shannon_equiv ψ p w i))))))
      have hEL := elim_until_left w pPos pNeg q a b t
      dsimp only at hEL
      rw [hPEq, hψEq, hEL]
      have hThetaEquiv : ∀ r,
          sholds w (.conj (imp (.conj (.neg a) (.neg b)) (.sUntil pNeg (disj q (.conj pNeg b))))
                          (imp b (.sUntil pPos (disj q (.conj pPos (.neg a)))))) r ↔
          sholds w Theta r := by
        intro r
        simp only [Theta, sholds, sholds_imp]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun ⟨hna, hnb⟩ => (hHnabEq w r hna hnb).mp (h1 ⟨hna, hnb⟩),
                 fun hb' => (hHbEq w r hb').mp (h2 hb')⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun ⟨hna, hnb⟩ => (hHnabEq w r hna hnb).mpr (h1 ⟨hna, hnb⟩),
                 fun hb' => (hHbEq w r hb').mpr (h2 hb')⟩
      have hG0 : sholds w (.sUntil (.conj (imp (.conj (.neg a) (.neg b)) (.sUntil pNeg (disj q (.conj pNeg b))))
                          (imp b (.sUntil pPos (disj q (.conj pPos (.neg a)))))) q) t ↔ sholds w g0 t := by
        rw [← hg0Eq]
        simp only [sholds]
        exact exists_congr (fun j => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' (fun r => imp_congr Iff.rfl (imp_congr Iff.rfl (hThetaEquiv r))))))
      have hPosDisj : sholds w (.sUntil pPos (disj q (.conj pPos (.neg a)))) t ↔
          sholds w gPosQ t ∨ sholds w hb5 t := by
        rw [← hgPosQEq, ← hhb5Eq]
        simp only [sholds, sholds_disj]
        constructor
        · rintro ⟨j, htj, h1 | h2, hp⟩
          · exact Or.inl ⟨j, htj, h1, hp⟩
          · exact Or.inr ⟨j, htj, h2, hp⟩
        · rintro (⟨j, htj, h1, hp⟩ | ⟨j, htj, h2, hp⟩)
          · exact ⟨j, htj, Or.inl h1, hp⟩
          · exact ⟨j, htj, Or.inr h2, hp⟩
      have hNegDisj : sholds w (.sUntil pNeg (disj q (.conj pNeg b))) t ↔
          sholds w gNegQ t ∨ sholds w hn5 t := by
        rw [← hgNegQEq, ← hhn5Eq]
        simp only [sholds, sholds_disj]
        constructor
        · rintro ⟨j, htj, h1 | h2, hp⟩
          · exact Or.inl ⟨j, htj, h1, hp⟩
          · exact Or.inr ⟨j, htj, h2, hp⟩
        · rintro (⟨j, htj, h1, hp⟩ | ⟨j, htj, h2, hp⟩)
          · exact ⟨j, htj, Or.inl h1, hp⟩
          · exact ⟨j, htj, Or.inr h2, hp⟩
      dsimp only [res]
      refine and_congr hG0 (and_congr ?_ ?_)
      · rw [sholds_imp, sholds_imp]
        exact imp_congr (by simp only [c, ← hψEq]) (hPosDisj.trans (sholds_disj ..).symm)
      · rw [sholds_imp, sholds_imp]
        exact imp_congr (by simp only [c, sholds, ← hψEq]) (hNegDisj.trans (sholds_disj ..).symm)

/-- Dual theorem: given a `FuturePool` `S`, any `p S⁺ q` with `p, q` separated and `untilSubs ⊆ S.elems`
    is equivalent to a `SeparatedS` formula with `untilSubs ⊆ S.elems` and `AtomsIn P`. -/
private theorem sep_since_pool {P : Nat → Prop} :
    ∀ (k : Nat) (S : FuturePool P), S.elems.length ≤ k →
      ∀ (p q : StrictLinear),
        SeparatedS p → SeparatedS q →
        AtomsIn P p → AtomsIn P q →
        (∀ χ ∈ untilSubs p, χ ∈ S.elems) →
        (∀ χ ∈ untilSubs q, χ ∈ S.elems) →
        ∃ g : StrictLinear,
          SeparatedS g ∧ AtomsIn P g ∧
          (∀ χ ∈ untilSubs g, χ ∈ S.elems) ∧
          (∀ w t, sholds w (.sSince p q) t ↔ sholds w g t)
  | 0, S, hLen, p, q, _, _, hAp, hAq, hSp, hSq => by
    have hNil : S.elems = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
    have hSp0 : untilSubs p = [] := by
      cases hp : untilSubs p with
      | nil => rfl
      | cons x xs => have := hSp x (by simp [hp]); rw [hNil] at this; cases this
    have hSq0 : untilSubs q = [] := by
      cases hq : untilSubs q with
      | nil => rfl
      | cons x xs => have := hSq x (by simp [hq]); rw [hNil] at this; cases this
    exact ⟨.sSince p q, .past (.sSince (purePastS_of_untilSubs_nil hSp0) (purePastS_of_untilSubs_nil hSq0)),
      ⟨hAp, hAq⟩, fun χ hχ => by simp [untilSubs, hSp0, hSq0] at hχ, fun _ _ => Iff.rfl⟩
  | k + 1, S, hLen, p, q, hpS, hqS, hAp, hAq, hSp, hSq => by
    by_cases hEmpty : S.elems = []
    · exact sep_since_pool 0 S (by simp [hEmpty]) p q hpS hqS hAp hAq hSp hSq
    · let ψ := maxBySize S.elems hEmpty
      have hψMem : ψ ∈ S.elems := maxBySize_mem S.elems hEmpty
      have hψMax : ∀ χ ∈ S.elems, χ.size ≤ ψ.size := maxBySize_ge S.elems hEmpty
      obtain ⟨a, b, hψEq⟩ := S.isUntil ψ hψMem
      have hψFut : PureFutureS ψ := S.isFuture ψ hψMem
      have hψAtoms : AtomsIn P ψ := S.atomsOk ψ hψMem
      have habFut : PureFutureS a ∧ PureFutureS b := by rw [hψEq] at hψFut; cases hψFut; exact ⟨‹_›, ‹_›⟩
      have habAtoms : AtomsIn P a ∧ AtomsIn P b := by rw [hψEq] at hψAtoms; exact hψAtoms
      let S' : FuturePool P :=
        { elems := S.elems.filter (fun z => decide (z ≠ ψ))
          isUntil := fun χ hχ => S.isUntil χ (List.mem_filter.mp hχ).1
          isFuture := fun χ hχ => S.isFuture χ (List.mem_filter.mp hχ).1
          atomsOk := fun χ hχ => S.atomsOk χ (List.mem_filter.mp hχ).1
          closed := fun χ hχ τ hτ => by
            have hχIn := (List.mem_filter.mp hχ).1
            have hχNe : χ ≠ ψ := of_decide_eq_true (List.mem_filter.mp hχ).2
            have hτIn := S.closed χ hχIn τ hτ
            apply List.mem_filter.mpr
            refine ⟨hτIn, decide_eq_true (fun hEq => ?_)⟩
            subst hEq
            obtain ⟨ca, cb, hχEq⟩ := S.isUntil χ hχIn
            rw [hχEq] at hτ
            simp only [untilSubs, List.mem_cons, List.mem_append] at hτ
            rcases hτ with h1 | h2 | h3
            · exact hχNe (hχEq.trans h1.symm)
            · have := untilSubs_size_le h2
              have hχle := hψMax χ hχIn
              rw [hχEq] at hχle; simp [size] at hχle; omega
            · have := untilSubs_size_le h3
              have hχle := hψMax χ hχIn
              rw [hχEq] at hχle; simp [size] at hχle; omega }
      have hLen' : S'.elems.length ≤ k := by
        have hlt := filter_ne_length_lt hψMem
        dsimp only [S']
        omega
      have hSubS' : ∀ χ ∈ S'.elems, χ ∈ S.elems := fun χ hχ => (List.mem_filter.mp hχ).1
      have hSa : ∀ χ ∈ untilSubs a, χ ∈ S'.elems := by
        intro χ hχ
        have hχIn : χ ∈ S.elems := S.closed ψ hψMem χ (by rw [hψEq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hχ))
        apply List.mem_filter.mpr
        refine ⟨hχIn, decide_eq_true (fun hEq => ?_)⟩
        have h1 := untilSubs_size_le hχ
        rw [hEq, hψEq] at h1; simp [size] at h1; omega
      have hSb : ∀ χ ∈ untilSubs b, χ ∈ S'.elems := by
        intro χ hχ
        have hχIn : χ ∈ S.elems := S.closed ψ hψMem χ (by rw [hψEq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hχ))
        apply List.mem_filter.mpr
        refine ⟨hχIn, decide_eq_true (fun hEq => ?_)⟩
        have h1 := untilSubs_size_le hχ
        rw [hEq, hψEq] at h1; simp [size] at h1; omega
      have ih : ∀ u v, SeparatedS u → SeparatedS v → AtomsIn P u → AtomsIn P v →
          (∀ χ ∈ untilSubs u, χ ∈ S'.elems) → (∀ χ ∈ untilSubs v, χ ∈ S'.elems) →
          ∃ g, SeparatedS g ∧ AtomsIn P g ∧ (∀ χ ∈ untilSubs g, χ ∈ S'.elems) ∧
            (∀ w t, sholds w (.sSince u v) t ↔ sholds w g t) :=
        sep_since_pool k S' hLen'
      let pPos := substBool ψ top p
      let pNeg := substBool ψ .bot p
      let qPos := substBool ψ top q
      let qNeg := substBool ψ .bot q
      have hpPosS : SeparatedS pPos := substBool_separated .top hpS
      have hpNegS : SeparatedS pNeg := substBool_separated (.fut .bot) hpS
      have hqPosS : SeparatedS qPos := substBool_separated .top hqS
      have hqNegS : SeparatedS qNeg := substBool_separated (.fut .bot) hqS
      have hpPosA : AtomsIn P pPos := substBool_atomsIn .top hAp
      have hpNegA : AtomsIn P pNeg := substBool_atomsIn trivial hAp
      have hqPosA : AtomsIn P qPos := substBool_atomsIn .top hAq
      have hqNegA : AtomsIn P qNeg := substBool_atomsIn trivial hAq
      have hpPosIn : ∀ χ ∈ untilSubs pPos, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_untilSubs_sub (by rfl) (fun c hc => hψMax c (hSp c hc)) hpS χ hχ
        exact List.mem_filter.mpr ⟨hSp χ r.1, decide_eq_true r.2⟩
      have hpNegIn : ∀ χ ∈ untilSubs pNeg, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_untilSubs_sub (by rfl) (fun c hc => hψMax c (hSp c hc)) hpS χ hχ
        exact List.mem_filter.mpr ⟨hSp χ r.1, decide_eq_true r.2⟩
      have hqPosIn : ∀ χ ∈ untilSubs qPos, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_untilSubs_sub (by rfl) (fun c hc => hψMax c (hSq c hc)) hqS χ hχ
        exact List.mem_filter.mpr ⟨hSq χ r.1, decide_eq_true r.2⟩
      have hqNegIn : ∀ χ ∈ untilSubs qNeg, χ ∈ S'.elems := fun χ hχ => by
        have r := substBool_untilSubs_sub (by rfl) (fun c hc => hψMax c (hSq c hc)) hqS χ hχ
        exact List.mem_filter.mpr ⟨hSq χ r.1, decide_eq_true r.2⟩
      have sepRightInS : ∀ u, SeparatedS u → AtomsIn P u → (∀ χ ∈ untilSubs u, χ ∈ S'.elems) →
          ∃ g, SeparatedS g ∧ AtomsIn P g ∧ (∀ χ ∈ untilSubs g, χ ∈ S.elems) ∧
            (∀ w t, sholds w (.sSince u q) t ↔ sholds w g t) := by
        intro u huS huA huIn
        obtain ⟨g1, hg1S, hg1A, hg1In, hg1Eq⟩ := ih (.conj u a) qPos
          (.conj huS (.fut habFut.1)) hqPosS ⟨huA, habAtoms.1⟩ hqPosA
          (fun χ hχ => (List.mem_append.mp hχ).elim (huIn χ) (hSa χ)) hqPosIn
        obtain ⟨g2, hg2S, hg2A, hg2In, hg2Eq⟩ := ih u (.conj u (.conj b g1))
          huS (.conj huS (.conj (.fut habFut.2) hg1S)) huA ⟨huA, habAtoms.2, hg1A⟩
          huIn (fun χ hχ => by
            simp only [untilSubs, List.mem_append] at hχ
            rcases hχ with h | h | h
            · exact huIn χ h
            · exact hSb χ h
            · exact hg1In χ h)
        obtain ⟨g3, hg3S, hg3A, hg3In, hg3Eq⟩ := ih (.conj u (.conj a (.neg b))) qNeg
          (.conj huS (.conj (.fut habFut.1) (.neg (.fut habFut.2)))) hqNegS
          ⟨huA, habAtoms.1, habAtoms.2⟩ hqNegA
          (fun χ hχ => by
            simp only [untilSubs, List.mem_append] at hχ
            rcases hχ with h | h | h
            · exact huIn χ h
            · exact hSa χ h
            · exact hSb χ h) hqNegIn
        obtain ⟨g4, hg4S, hg4A, hg4In, hg4Eq⟩ := ih u (.conj u (.conj (.neg a) (.conj (.neg b) g3)))
          huS (.conj huS (.conj (.neg (.fut habFut.1)) (.conj (.neg (.fut habFut.2)) hg3S)))
          huA ⟨huA, habAtoms.1, habAtoms.2, hg3A⟩ huIn (fun χ hχ => by
            simp only [untilSubs, List.mem_append] at hχ
            rcases hχ with h | h | h | h
            · exact huIn χ h
            · exact hSa χ h
            · exact hSb χ h
            · exact hg3In χ h)
        let gPos := disj g2 (disj (.conj b g1) (.conj a (.conj ψ g1)))
        let gNeg := disj (.conj (.neg b) (.conj (disj (.neg a) (.neg ψ)) g3)) g4
        refine ⟨disj gPos gNeg,
          .disj (.disj hg2S (.disj (.conj (.fut habFut.2) hg1S) (.conj (.fut habFut.1) (.conj (.fut hψFut) hg1S))))
                (.disj (.conj (.neg (.fut habFut.2)) (.conj (.disj (.neg (.fut habFut.1)) (.neg (.fut hψFut))) hg3S)) hg4S),
          .disj (.disj hg2A (.disj ⟨habAtoms.2, hg1A⟩ ⟨habAtoms.1, hψAtoms, hg1A⟩))
                (.disj ⟨habAtoms.2, .disj habAtoms.1 hψAtoms, hg3A⟩ hg4A),
          fun χ hχ => by
            simp only [gPos, gNeg, disj, untilSubs, List.mem_append, or_assoc] at hχ
            rcases hχ with h | h | h | h | h | h | h | h | h | h | h
            · exact hSubS' χ (hg2In χ h)
            · exact hSubS' χ (hSb χ h)
            · exact hSubS' χ (hg1In χ h)
            · exact hSubS' χ (hSa χ h)
            · exact S.closed ψ hψMem χ h
            · exact hSubS' χ (hg1In χ h)
            · exact hSubS' χ (hSb χ h)
            · exact hSubS' χ (hSa χ h)
            · exact S.closed ψ hψMem χ h
            · exact hSubS' χ (hg3In χ h)
            · exact hSubS' χ (hg4In χ h),
          fun w t => ?_⟩
        have hSplitQ : sholds w (.sSince u q) t ↔
            sholds w (.sSince u (.conj qPos ψ)) t ∨ sholds w (.sSince u (.conj qNeg (.neg ψ))) t := by
          simp only [sholds]
          constructor
          · rintro ⟨j, hjt, hqj, hu⟩
            rcases (sholds_disj ..).mp ((shannon_equiv ψ q w j).mp hqj) with h1 | h2
            · exact Or.inl ⟨j, hjt, h1, hu⟩
            · exact Or.inr ⟨j, hjt, h2, hu⟩
          · rintro (⟨j, hjt, h1, hu⟩ | ⟨j, hjt, h2, hu⟩)
            · exact ⟨j, hjt, (shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inl h1)), hu⟩
            · exact ⟨j, hjt, (shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inr h2)), hu⟩
        rw [hSplitQ, sholds_disj]
        apply or_congr
        · rw [hψEq, elim_since_right_pos]
          simp only [gPos, sholds_disj]
          have hCong2 : sholds w (.sSince u (.conj u (.conj b (.sSince (.conj u a) qPos)))) t ↔ sholds w g2 t := by
            rw [← hg2Eq]
            exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (hg1Eq w j))) Iff.rfl)
          rw [hCong2]
          apply or_congr Iff.rfl
          apply or_congr
          · exact and_congr Iff.rfl (hg1Eq w t)
          · exact and_congr Iff.rfl (and_congr (by rw [← hψEq]) (hg1Eq w t))
        · rw [hψEq, elim_since_right_neg]
          simp only [gNeg, sholds_disj]
          have hCong4 : sholds w (.sSince u (.conj u (.conj (.neg a) (.conj (.neg b) (.sSince (.conj u (.conj a (.neg b))) qNeg))))) t ↔ sholds w g4 t := by
            rw [← hg4Eq]
            exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hg3Eq w j)))) Iff.rfl)
          rw [hCong4]
          apply or_congr _ Iff.rfl
          exact and_congr Iff.rfl (and_congr (by simp only [sholds_disj, sholds, ← hψEq]) (hg3Eq w t))
      obtain ⟨hb1, hhb1S, hhb1A, hhb1In, hhb1Eq⟩ := ih (.conj pPos a) qPos
        (.conj hpPosS (.fut habFut.1)) hqPosS ⟨hpPosA, habAtoms.1⟩ hqPosA
        (fun χ hχ => (List.mem_append.mp hχ).elim (hpPosIn χ) (hSa χ)) hqPosIn
      obtain ⟨hb2, hhb2S, hhb2A, hhb2In, hhb2Eq⟩ := ih pPos (.conj pPos (.conj b hb1))
        hpPosS (.conj hpPosS (.conj (.fut habFut.2) hhb1S)) hpPosA ⟨hpPosA, habAtoms.2, hhb1A⟩
        hpPosIn (fun χ hχ => by
          simp only [untilSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpPosIn χ h
          · exact hSb χ h
          · exact hhb1In χ h)
      obtain ⟨hb3, hhb3S, hhb3A, hhb3In, hhb3Eq⟩ := ih (.conj pPos (.conj a (.neg b))) qNeg
        (.conj hpPosS (.conj (.fut habFut.1) (.neg (.fut habFut.2)))) hqNegS
        ⟨hpPosA, habAtoms.1, habAtoms.2⟩ hqNegA
        (fun χ hχ => by
          simp only [untilSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpPosIn χ h
          · exact hSa χ h
          · exact hSb χ h) hqNegIn
      obtain ⟨hb4, hhb4S, hhb4A, hhb4In, hhb4Eq⟩ := ih pPos (.conj pPos (.conj (.neg a) (.conj (.neg b) hb3)))
        hpPosS (.conj hpPosS (.conj (.neg (.fut habFut.1)) (.conj (.neg (.fut habFut.2)) hhb3S)))
        hpPosA ⟨hpPosA, habAtoms.1, habAtoms.2, hhb3A⟩ hpPosIn (fun χ hχ => by
          simp only [untilSubs, List.mem_append] at hχ
          rcases hχ with h | h | h | h
          · exact hpPosIn χ h
          · exact hSa χ h
          · exact hSb χ h
          · exact hhb3In χ h)
      obtain ⟨hb5, hhb5S, hhb5A, hhb5In, hhb5Eq⟩ := ih pPos (.conj pPos (.neg a))
        hpPosS (.conj hpPosS (.neg (.fut habFut.1))) hpPosA ⟨hpPosA, habAtoms.1⟩
        hpPosIn (fun χ hχ => (List.mem_append.mp hχ).elim (hpPosIn χ) (hSa χ))
      let H_b := disj (disj hb1 hb2) (disj hb4 hb5)
      have hHbEq : ∀ w r, sholds w b r →
          (sholds w (.sSince pPos (disj q (.conj pPos (.neg a)))) r ↔ sholds w H_b r) := by
        intro w r hbr
        have hSplit : sholds w (.sSince pPos (disj q (.conj pPos (.neg a)))) r ↔
            sholds w (.sSince pPos (.conj qPos ψ)) r ∨
            sholds w (.sSince pPos (.conj qNeg (.neg ψ))) r ∨
            sholds w (.sSince pPos (.conj pPos (.neg a))) r := by
          simp only [sholds_disj, sholds]
          constructor
          · rintro ⟨j, hjr, hqj | hpa, hp⟩
            · rcases (sholds_disj ..).mp ((shannon_equiv ψ q w j).mp hqj) with h1 | h2
              · exact Or.inl ⟨j, hjr, h1, hp⟩
              · exact Or.inr (Or.inl ⟨j, hjr, h2, hp⟩)
            · exact Or.inr (Or.inr ⟨j, hjr, hpa, hp⟩)
          · rintro (⟨j, hjr, h1, hp⟩ | ⟨j, hjr, h2, hp⟩ | ⟨j, hjr, hpa, hp⟩)
            · exact ⟨j, hjr, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inl h1))), hp⟩
            · exact ⟨j, hjr, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inr h2))), hp⟩
            · exact ⟨j, hjr, Or.inr hpa, hp⟩
        rw [hSplit, hψEq, elim_since_right_pos_at_b w pPos qPos a b r hbr,
          elim_since_right_neg_at_b w pPos qNeg a b r hbr]
        simp only [H_b, sholds_disj]
        have hCong2 : sholds w (.sSince pPos (.conj pPos (.conj b (.sSince (.conj pPos a) qPos)))) r ↔ sholds w hb2 r := by
          rw [← hhb2Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (hhb1Eq w j))) Iff.rfl)
        have hCong4 : sholds w (.sSince pPos (.conj pPos (.conj (.neg a) (.conj (.neg b) (.sSince (.conj pPos (.conj a (.neg b))) qNeg))))) r ↔ sholds w hb4 r := by
          rw [← hhb4Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hhb3Eq w j)))) Iff.rfl)
        rw [hhb1Eq, hCong2, hCong4, hhb5Eq]
      obtain ⟨hn1, hhn1S, hhn1A, hhn1In, hhn1Eq⟩ := ih (.conj pNeg a) qPos
        (.conj hpNegS (.fut habFut.1)) hqPosS ⟨hpNegA, habAtoms.1⟩ hqPosA
        (fun χ hχ => (List.mem_append.mp hχ).elim (hpNegIn χ) (hSa χ)) hqPosIn
      obtain ⟨hn2, hhn2S, hhn2A, hhn2In, hhn2Eq⟩ := ih pNeg (.conj pNeg (.conj b hn1))
        hpNegS (.conj hpNegS (.conj (.fut habFut.2) hhn1S)) hpNegA ⟨hpNegA, habAtoms.2, hhn1A⟩
        hpNegIn (fun χ hχ => by
          simp only [untilSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpNegIn χ h
          · exact hSb χ h
          · exact hhn1In χ h)
      obtain ⟨hn3, hhn3S, hhn3A, hhn3In, hhn3Eq⟩ := ih (.conj pNeg (.conj a (.neg b))) qNeg
        (.conj hpNegS (.conj (.fut habFut.1) (.neg (.fut habFut.2)))) hqNegS
        ⟨hpNegA, habAtoms.1, habAtoms.2⟩ hqNegA
        (fun χ hχ => by
          simp only [untilSubs, List.mem_append] at hχ
          rcases hχ with h | h | h
          · exact hpNegIn χ h
          · exact hSa χ h
          · exact hSb χ h) hqNegIn
      obtain ⟨hn4, hhn4S, hhn4A, hhn4In, hhn4Eq⟩ := ih pNeg (.conj pNeg (.conj (.neg a) (.conj (.neg b) hn3)))
        hpNegS (.conj hpNegS (.conj (.neg (.fut habFut.1)) (.conj (.neg (.fut habFut.2)) hhn3S)))
        hpNegA ⟨hpNegA, habAtoms.1, habAtoms.2, hhn3A⟩ hpNegIn (fun χ hχ => by
          simp only [untilSubs, List.mem_append] at hχ
          rcases hχ with h | h | h | h
          · exact hpNegIn χ h
          · exact hSa χ h
          · exact hSb χ h
          · exact hhn3In χ h)
      obtain ⟨hn5, hhn5S, hhn5A, hhn5In, hhn5Eq⟩ := ih pNeg (.conj pNeg b)
        hpNegS (.conj hpNegS (.fut habFut.2)) hpNegA ⟨hpNegA, habAtoms.2⟩
        hpNegIn (fun χ hχ => (List.mem_append.mp hχ).elim (hpNegIn χ) (hSb χ))
      let H_nab := disj hn2 (disj (disj hn3 hn4) hn5)
      have hHnabEq : ∀ w r, ¬ sholds w a r → ¬ sholds w b r →
          (sholds w (.sSince pNeg (disj q (.conj pNeg b))) r ↔ sholds w H_nab r) := by
        intro w r hnar hnbr
        have hSplit : sholds w (.sSince pNeg (disj q (.conj pNeg b))) r ↔
            sholds w (.sSince pNeg (.conj qPos ψ)) r ∨
            sholds w (.sSince pNeg (.conj qNeg (.neg ψ))) r ∨
            sholds w (.sSince pNeg (.conj pNeg b)) r := by
          simp only [sholds_disj, sholds]
          constructor
          · rintro ⟨j, hjr, hqj | hpb, hp⟩
            · rcases (sholds_disj ..).mp ((shannon_equiv ψ q w j).mp hqj) with h1 | h2
              · exact Or.inl ⟨j, hjr, h1, hp⟩
              · exact Or.inr (Or.inl ⟨j, hjr, h2, hp⟩)
            · exact Or.inr (Or.inr ⟨j, hjr, hpb, hp⟩)
          · rintro (⟨j, hjr, h1, hp⟩ | ⟨j, hjr, h2, hp⟩ | ⟨j, hjr, hpb, hp⟩)
            · exact ⟨j, hjr, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inl h1))), hp⟩
            · exact ⟨j, hjr, Or.inl ((shannon_equiv ψ q w j).mpr ((sholds_disj ..).mpr (Or.inr h2))), hp⟩
            · exact ⟨j, hjr, Or.inr hpb, hp⟩
        rw [hSplit, hψEq, elim_since_right_pos_at_nab w pNeg qPos a b r hnar hnbr,
          elim_since_right_neg_at_nab w pNeg qNeg a b r hnar hnbr]
        simp only [H_nab, sholds_disj]
        have hCong2 : sholds w (.sSince pNeg (.conj pNeg (.conj b (.sSince (.conj pNeg a) qPos)))) r ↔ sholds w hn2 r := by
          rw [← hhn2Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (hhn1Eq w j))) Iff.rfl)
        have hCong4 : sholds w (.sSince pNeg (.conj pNeg (.conj (.neg a) (.conj (.neg b) (.sSince (.conj pNeg (.conj a (.neg b))) qNeg))))) r ↔ sholds w hn4 r := by
          rw [← hhn4Eq]
          exact exists_congr fun j => and_congr Iff.rfl (and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (hhn3Eq w j)))) Iff.rfl)
        rw [hCong2, hhn3Eq, hCong4, hhn5Eq]
      let Xi := StrictLinear.conj (imp (.conj (.neg a) (.neg b)) H_nab) (imp b H_b)
      have hXiS : SeparatedS Xi :=
        .conj (.imp (.conj (.neg (.fut habFut.1)) (.neg (.fut habFut.2)))
                (.disj hhn2S (.disj (.disj hhn3S hhn4S) hhn5S)))
              (.imp (.fut habFut.2)
                (.disj (.disj hhb1S hhb2S) (.disj hhb4S hhb5S)))
      have hXiA : AtomsIn P Xi :=
        ⟨.imp ⟨habAtoms.1, habAtoms.2⟩ (.disj hhn2A (.disj (.disj hhn3A hhn4A) hhn5A)),
         .imp habAtoms.2 (.disj (.disj hhb1A hhb2A) (.disj hhb4A hhb5A))⟩
      have hXiIn : ∀ χ ∈ untilSubs Xi, χ ∈ S'.elems := by
        intro χ hχ
        simp only [Xi, H_nab, H_b, imp, disj, untilSubs, List.mem_append] at hχ
        rcases hχ with (((h | h) | (h | ((h | h) | h))) | (h | ((h | h) | (h | h))))
        · exact hSa χ h
        · exact hSb χ h
        · exact hhn2In χ h
        · exact hhn3In χ h
        · exact hhn4In χ h
        · exact hhn5In χ h
        · exact hSb χ h
        · exact hhb1In χ h
        · exact hhb2In χ h
        · exact hhb4In χ h
        · exact hhb5In χ h
      obtain ⟨g0, hg0S, hg0A, hg0In, hg0Eq⟩ := sepRightInS Xi hXiS hXiA hXiIn
      obtain ⟨gPosQ, hgPosQS, hgPosQA, hgPosQIn, hgPosQEq⟩ := sepRightInS pPos hpPosS hpPosA hpPosIn
      obtain ⟨gNegQ, hgNegQS, hgNegQA, hgNegQIn, hgNegQEq⟩ := sepRightInS pNeg hpNegS hpNegA hpNegIn
      let d := disj b (.conj a ψ)
      let res := StrictLinear.conj g0 (.conj (imp d (disj gPosQ hb5)) (imp (.neg d) (disj gNegQ hn5)))
      refine ⟨res,
        .conj hg0S (.conj (.imp (.disj (.fut habFut.2) (.conj (.fut habFut.1) (.fut hψFut))) (.disj hgPosQS hhb5S))
                          (.imp (.neg (.disj (.fut habFut.2) (.conj (.fut habFut.1) (.fut hψFut)))) (.disj hgNegQS hhn5S))),
        ⟨hg0A, .imp (.disj habAtoms.2 ⟨habAtoms.1, hψAtoms⟩) (.disj hgPosQA hhb5A),
               .imp (.disj habAtoms.2 ⟨habAtoms.1, hψAtoms⟩) (.disj hgNegQA hhn5A)⟩,
        fun χ hχ => by
          simp only [res, d, imp, disj, untilSubs, List.mem_append] at hχ
          rcases hχ with (h | ((h | h | h) | (h | h)) | ((h | h | h) | (h | h)))
          · exact hg0In χ h
          · exact hSubS' χ (hSb χ h)
          · exact hSubS' χ (hSa χ h)
          · exact S.closed ψ hψMem χ h
          · exact hgPosQIn χ h
          · exact hSubS' χ (hhb5In χ h)
          · exact hSubS' χ (hSb χ h)
          · exact hSubS' χ (hSa χ h)
          · exact S.closed ψ hψMem χ h
          · exact hgNegQIn χ h
          · exact hSubS' χ (hhn5In χ h),
        fun w t => ?_⟩
      have hPEq : sholds w (.sSince p q) t ↔
          sholds w (.sSince (disj (.conj pPos ψ) (.conj pNeg (.neg ψ))) q) t := by
        simp only [sholds]
        exact exists_congr (fun j => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' (fun i => imp_congr Iff.rfl (imp_congr Iff.rfl (shannon_equiv ψ p w i))))))
      have hEL := elim_since_left w pPos pNeg q a b t
      dsimp only at hEL
      rw [hPEq, hψEq, hEL]
      have hXiEquiv : ∀ r,
          sholds w (.conj (imp (.conj (.neg a) (.neg b)) (.sSince pNeg (disj q (.conj pNeg b))))
                          (imp b (.sSince pPos (disj q (.conj pPos (.neg a)))))) r ↔
          sholds w Xi r := by
        intro r
        simp only [Xi, sholds, sholds_imp]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun ⟨hna, hnb⟩ => (hHnabEq w r hna hnb).mp (h1 ⟨hna, hnb⟩),
                 fun hb' => (hHbEq w r hb').mp (h2 hb')⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun ⟨hna, hnb⟩ => (hHnabEq w r hna hnb).mpr (h1 ⟨hna, hnb⟩),
                 fun hb' => (hHbEq w r hb').mpr (h2 hb')⟩
      have hG0 : sholds w (.sSince (.conj (imp (.conj (.neg a) (.neg b)) (.sSince pNeg (disj q (.conj pNeg b))))
                          (imp b (.sSince pPos (disj q (.conj pPos (.neg a)))))) q) t ↔ sholds w g0 t := by
        rw [← hg0Eq]
        simp only [sholds]
        exact exists_congr (fun j => and_congr Iff.rfl (and_congr Iff.rfl
          (forall_congr' (fun r => imp_congr Iff.rfl (imp_congr Iff.rfl (hXiEquiv r))))))
      have hPosDisj : sholds w (.sSince pPos (disj q (.conj pPos (.neg a)))) t ↔
          sholds w gPosQ t ∨ sholds w hb5 t := by
        rw [← hgPosQEq, ← hhb5Eq]
        simp only [sholds, sholds_disj]
        constructor
        · rintro ⟨j, hjt, h1 | h2, hp⟩
          · exact Or.inl ⟨j, hjt, h1, hp⟩
          · exact Or.inr ⟨j, hjt, h2, hp⟩
        · rintro (⟨j, hjt, h1, hp⟩ | ⟨j, hjt, h2, hp⟩)
          · exact ⟨j, hjt, Or.inl h1, hp⟩
          · exact ⟨j, hjt, Or.inr h2, hp⟩
      have hNegDisj : sholds w (.sSince pNeg (disj q (.conj pNeg b))) t ↔
          sholds w gNegQ t ∨ sholds w hn5 t := by
        rw [← hgNegQEq, ← hhn5Eq]
        simp only [sholds, sholds_disj]
        constructor
        · rintro ⟨j, hjt, h1 | h2, hp⟩
          · exact Or.inl ⟨j, hjt, h1, hp⟩
          · exact Or.inr ⟨j, hjt, h2, hp⟩
        · rintro (⟨j, hjt, h1, hp⟩ | ⟨j, hjt, h2, hp⟩)
          · exact ⟨j, hjt, Or.inl h1, hp⟩
          · exact ⟨j, hjt, Or.inr h2, hp⟩
      dsimp only [res]
      refine and_congr hG0 (and_congr ?_ ?_)
      · rw [sholds_imp, sholds_imp]
        exact imp_congr (by simp only [d, ← hψEq]) (hPosDisj.trans (sholds_disj ..).symm)
      · rw [sholds_imp, sholds_imp]
        exact imp_congr (by simp only [d, sholds, ← hψEq]) (hNegDisj.trans (sholds_disj ..).symm)

/-- Full Gabbay separation on `StrictLinear`. -/
theorem separate {P : Nat → Prop} (f : StrictLinear) (hA : AtomsIn P f) :
    ∃ g : StrictLinear, SeparatedS g ∧ AtomsIn P g ∧ ∀ w t, sholds w f t ↔ sholds w g t := by
  induction f with
  | atom p => exact ⟨.atom p, .fut (.atom p), hA, fun _ _ => Iff.rfl⟩
  | bot => exact ⟨.bot, .fut .bot, trivial, fun _ _ => Iff.rfl⟩
  | neg a ih =>
    obtain ⟨ga, hgaS, hgaA, hgaEq⟩ := ih hA
    exact ⟨.neg ga, .neg hgaS, hgaA, fun w t => not_congr (hgaEq w t)⟩
  | conj a b ia ib =>
    obtain ⟨ga, hgaS, hgaA, hgaEq⟩ := ia hA.1
    obtain ⟨gb, hgbS, hgbA, hgbEq⟩ := ib hA.2
    exact ⟨.conj ga gb, .conj hgaS hgbS, ⟨hgaA, hgbA⟩, fun w t => and_congr (hgaEq w t) (hgbEq w t)⟩
  | sUntil a b ia ib =>
    obtain ⟨ga, hgaS, hgaA, hgaEq⟩ := ia hA.1
    obtain ⟨gb, hgbS, hgbA, hgbEq⟩ := ib hA.2
    let S : PastPool P :=
      { elems := sinceSubs ga ++ sinceSubs gb
        isSince := fun χ hχ => (List.mem_append.mp hχ).elim sinceSubs_mem_isSince sinceSubs_mem_isSince
        isPast := fun χ hχ => (List.mem_append.mp hχ).elim
          (sinceSubs_of_separated_purePast hgaS) (sinceSubs_of_separated_purePast hgbS)
        atomsOk := fun χ hχ => (List.mem_append.mp hχ).elim
          (sinceSubs_atomsIn hgaA) (sinceSubs_atomsIn hgbA)
        closed := fun χ hχ τ hτ => (List.mem_append.mp hχ).elim
          (fun h => List.mem_append_left _ (sinceSubs_trans h hτ))
          (fun h => List.mem_append_right _ (sinceSubs_trans h hτ)) }
    obtain ⟨g, hgS, hgA, _, hgEq⟩ := sep_until_pool S.elems.length S (Nat.le_refl _) ga gb
      hgaS hgbS hgaA hgbA (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    refine ⟨g, hgS, hgA, fun w t => ?_⟩
    rw [← hgEq w t]
    simp only [sholds, hgaEq, hgbEq]
  | sSince a b ia ib =>
    obtain ⟨ga, hgaS, hgaA, hgaEq⟩ := ia hA.1
    obtain ⟨gb, hgbS, hgbA, hgbEq⟩ := ib hA.2
    let S : FuturePool P :=
      { elems := untilSubs ga ++ untilSubs gb
        isUntil := fun χ hχ => (List.mem_append.mp hχ).elim untilSubs_mem_isUntil untilSubs_mem_isUntil
        isFuture := fun χ hχ => (List.mem_append.mp hχ).elim
          (untilSubs_of_separated_pureFuture hgaS) (untilSubs_of_separated_pureFuture hgbS)
        atomsOk := fun χ hχ => (List.mem_append.mp hχ).elim
          (untilSubs_atomsIn hgaA) (untilSubs_atomsIn hgbA)
        closed := fun χ hχ τ hτ => (List.mem_append.mp hχ).elim
          (fun h => List.mem_append_left _ (untilSubs_trans h hτ))
          (fun h => List.mem_append_right _ (untilSubs_trans h hτ)) }
    obtain ⟨g, hgS, hgA, _, hgEq⟩ := sep_since_pool S.elems.length S (Nat.le_refl _) ga gb
      hgaS hgbS hgaA hgbA (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)
    refine ⟨g, hgS, hgA, fun w t => ?_⟩
    rw [← hgEq w t]
    simp only [sholds, hgaEq, hgbEq]

/-- Evaluate pure-past components at position `0` (where every `sSince` is `False`). -/
def evalPastAtZero : StrictLinear → StrictLinear
  | .atom p => .atom p
  | .bot => .bot
  | .neg a => .neg (evalPastAtZero a)
  | .conj a b => .conj (evalPastAtZero a) (evalPastAtZero b)
  | .sUntil a b => .sUntil a b
  | .sSince _ _ => .bot

theorem evalPastAtZero_pureFuture {f : StrictLinear} (hf : SeparatedS f) :
    PureFutureS (evalPastAtZero f) := by
  induction hf with
  | fut h =>
    induction h with
    | atom p => exact .atom p
    | bot => exact .bot
    | neg _ ih => exact .neg ih
    | conj _ _ ia ib => exact .conj ia ib
    | sUntil ha hb => exact .sUntil ha hb
  | past h =>
    induction h with
    | atom p => exact .atom p
    | bot => exact .bot
    | neg _ ih => exact .neg ih
    | conj _ _ ia ib => exact .conj ia ib
    | sSince _ _ => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib

theorem evalPastAtZero_atomsIn {P : Nat → Prop} {f : StrictLinear} (hA : AtomsIn P f) :
    AtomsIn P (evalPastAtZero f) := by
  induction f with
  | atom p => exact hA
  | bot => trivial
  | neg a ih => exact ih hA
  | conj a b ia ib => exact ⟨ia hA.1, ib hA.2⟩
  | sUntil a b _ _ => exact hA
  | sSince _ _ => trivial

theorem evalPastAtZero_sholds {f : StrictLinear} (w : Word) :
    sholds w f 0 ↔ sholds w (evalPastAtZero f) 0 := by
  induction f with
  | atom | bot | sUntil => exact Iff.rfl
  | neg a ih => exact not_congr ih
  | conj a b ia ib => exact and_congr ia ib
  | sSince a b _ _ =>
    simp only [evalPastAtZero, sholds]
    constructor
    · rintro ⟨j, hj, _⟩; omega
    · intro h; exact h.elim

end StrictLinear

/-! ### 6. Translation between `Formula n` and `StrictLinear` -/

section Bridge
variable {n : Nat}
local notation "F" => Formula n

/-- A separated linear formula in the object language: a boolean combination of
    `PastMonitor.Future` and `LinearWords.PurePast` formulas. -/
inductive SeparatedFormula : F → Prop where
  | fut {a : F} : PastMonitor.Future a → SeparatedFormula a
  | past {a : F} : LinearWords.PurePast a → SeparatedFormula a
  | neg {a : F} : SeparatedFormula a → SeparatedFormula (neg a)
  | conj {a b : F} : SeparatedFormula a → SeparatedFormula b → SeparatedFormula (conj a b)

theorem SeparatedFormula.linear {f : F} (h : SeparatedFormula f) : Linear f := by
  induction h with
  | fut hf => exact future_linear hf
  | past hp => exact hp.linear
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib

def toStrict : F → StrictLinear
  | .atom p => .atom p
  | .bot => .bot
  | .neg a => .neg (toStrict a)
  | .conj a b => .conj (toStrict a) (toStrict b)
  | .nextTime a => .sUntil .bot (toStrict a)
  | .untilF a b => StrictLinear.disj (toStrict b) (.conj (toStrict a) (.sUntil (toStrict a) (toStrict b)))
  | .previous a => .sSince .bot (toStrict a)
  | .since a b => StrictLinear.disj (toStrict b) (.conj (toStrict a) (.sSince (toStrict a) (toStrict b)))
  | .can _ _ => .bot

def fromStrict : StrictLinear → F
  | .atom p => .atom p
  | .bot => .bot
  | .neg a => .neg (fromStrict a)
  | .conj a b => .conj (fromStrict a) (fromStrict b)
  | .sUntil a b => .nextTime (.untilF (fromStrict a) (fromStrict b))
  | .sSince a b => .previous (.since (fromStrict a) (fromStrict b))

theorem toStrict_atomsIn {P : Nat → Prop} {f : F} (hLin : Linear f)
    (hAtoms : ∀ p ∈ LinearWords.atoms f, P p) :
    StrictLinear.AtomsIn P (toStrict f) := by
  induction hLin with
  | atom p => exact hAtoms p (by simp [LinearWords.atoms])
  | bot => trivial
  | neg _ ih => exact ih hAtoms
  | conj _ _ ia ib =>
    exact ⟨ia (fun p hp => hAtoms p (List.mem_append_left _ hp)),
           ib (fun p hp => hAtoms p (List.mem_append_right _ hp))⟩
  | next _ ih => exact ⟨trivial, ih hAtoms⟩
  | previous _ ih => exact ⟨trivial, ih hAtoms⟩
  | untilCase _ _ ia ib =>
    have h1 := ia (fun p hp => hAtoms p (List.mem_append_left _ hp))
    have h2 := ib (fun p hp => hAtoms p (List.mem_append_right _ hp))
    exact StrictLinear.AtomsIn.disj h2 ⟨h1, h1, h2⟩
  | since _ _ ia ib =>
    have h1 := ia (fun p hp => hAtoms p (List.mem_append_left _ hp))
    have h2 := ib (fun p hp => hAtoms p (List.mem_append_right _ hp))
    exact StrictLinear.AtomsIn.disj h2 ⟨h1, h1, h2⟩

theorem fromStrict_atomsIn {P : Nat → Prop} {s : StrictLinear} (hA : StrictLinear.AtomsIn P s) :
    ∀ p ∈ LinearWords.atoms (fromStrict (n := n) s), P p := by
  induction s with
  | atom q =>
    intro p hp; simp only [fromStrict, LinearWords.atoms, List.mem_singleton] at hp
    exact hp ▸ hA
  | bot => intro p hp; simp [fromStrict, LinearWords.atoms] at hp
  | neg a ih => exact ih hA
  | conj a b ia ib | sUntil a b ia ib | sSince a b ia ib =>
    intro p hp
    simp only [fromStrict, LinearWords.atoms, List.mem_append] at hp
    exact hp.elim (ia hA.1 p) (ib hA.2 p)

theorem fromStrict_future {s : StrictLinear} (h : StrictLinear.PureFutureS s) :
    PastMonitor.Future (fromStrict (n := n) s) := by
  induction h with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib
  | sUntil _ _ ia ib => exact .next (.untilCase ia ib)

theorem fromStrict_past {s : StrictLinear} (h : StrictLinear.PurePastS s) :
    LinearWords.PurePast (fromStrict (n := n) s) := by
  induction h with
  | atom p => exact .atom p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .both ia ib
  | sSince _ _ ia ib => exact .prior (.since ia ib)

theorem fromStrict_separated {s : StrictLinear} (h : StrictLinear.SeparatedS s) :
    SeparatedFormula (fromStrict (n := n) s) := by
  induction h with
  | fut hf => exact .fut (fromStrict_future hf)
  | past hp => exact .past (fromStrict_past hp)
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib

theorem toStrict_holds (w : Word) {f : F} (hLin : Linear f) (k : Nat) :
    LinearWords.holds w f k ↔ StrictLinear.sholds w (toStrict f) k := by
  induction hLin generalizing k with
  | atom p => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg _ ih => exact not_congr (ih k)
  | conj _ _ ia ib => exact and_congr (ia k) (ib k)
  | @next a _ ih =>
    simp only [LinearWords.holds, toStrict, StrictLinear.sholds]
    constructor
    · intro h
      refine ⟨k + 1, by omega, (ih (k + 1)).mp h, fun i hi1 hi2 => by omega⟩
    · rintro ⟨j, hkj, hbj, hbot⟩
      have hj : j = k + 1 := Classical.byContradiction (fun hne => hbot (k + 1) (by omega) (by omega))
      subst hj
      exact (ih (k + 1)).mpr hbj
  | @previous a _ ih =>
    simp only [LinearWords.holds, toStrict, StrictLinear.sholds]
    constructor
    · rintro ⟨hk, h⟩
      refine ⟨k - 1, by omega, (ih (k - 1)).mp h, fun i hi1 hi2 => by omega⟩
    · rintro ⟨j, hjk, hbj, hbot⟩
      have hj : j = k - 1 := Classical.byContradiction (fun hne => hbot (k - 1) (by omega) (by omega))
      subst hj
      exact ⟨by omega, (ih (k - 1)).mpr hbj⟩
  | @untilCase a b _ _ ia ib =>
    simp only [LinearWords.holds, toStrict, StrictLinear.sholds_disj, StrictLinear.sholds]
    constructor
    · rintro ⟨j, hkj, hbj, ha⟩
      by_cases hjeq : j = k
      · subst hjeq; exact Or.inl ((ib j).mp hbj)
      · exact Or.inr ⟨(ia k).mp (ha k (Nat.le_refl _) (by omega)),
          ⟨j, by omega, (ib j).mp hbj, fun i hi1 hi2 => (ia i).mp (ha i (by omega) hi2)⟩⟩
    · rintro (hbk | ⟨hak, ⟨j, hkj, hbj, ha⟩⟩)
      · exact ⟨k, Nat.le_refl _, (ib k).mpr hbk, fun i hi1 hi2 => by omega⟩
      · refine ⟨j, by omega, (ib j).mpr hbj, fun i hi1 hi2 => ?_⟩
        by_cases hieq : i = k
        · exact hieq ▸ (ia k).mpr hak
        · exact (ia i).mpr (ha i (by omega) hi2)
  | @since a b _ _ ia ib =>
    simp only [LinearWords.holds, toStrict, StrictLinear.sholds_disj, StrictLinear.sholds]
    constructor
    · rintro ⟨j, hjk, hbj, ha⟩
      by_cases hjeq : j = k
      · subst hjeq; exact Or.inl ((ib j).mp hbj)
      · exact Or.inr ⟨(ia k).mp (ha k (by omega) (Nat.le_refl _)),
          ⟨j, by omega, (ib j).mp hbj, fun i hi1 hi2 => (ia i).mp (ha i hi1 (by omega))⟩⟩
    · rintro (hbk | ⟨hak, ⟨j, hjk, hbj, ha⟩⟩)
      · exact ⟨k, Nat.le_refl _, (ib k).mpr hbk, fun i hi1 hi2 => by omega⟩
      · refine ⟨j, by omega, (ib j).mpr hbj, fun i hi1 hi2 => ?_⟩
        by_cases hieq : i = k
        · exact hieq ▸ (ia k).mpr hak
        · exact (ia i).mpr (ha i hi1 (by omega))

theorem fromStrict_holds (w : Word) (s : StrictLinear) (k : Nat) :
    LinearWords.holds w (fromStrict (n := n) s) k ↔ StrictLinear.sholds w s k := by
  induction s generalizing k with
  | atom p => exact Iff.rfl
  | bot => exact Iff.rfl
  | neg a ih => exact not_congr (ih k)
  | conj a b ia ib => exact and_congr (ia k) (ib k)
  | sUntil a b ia ib =>
    simp only [fromStrict, LinearWords.holds, StrictLinear.sholds]
    constructor
    · rintro ⟨j, hj, hbj, ha⟩
      exact ⟨j, by omega, (ib j).mp hbj, fun i hi1 hi2 => (ia i).mp (ha i (by omega) hi2)⟩
    · rintro ⟨j, hj, hbj, ha⟩
      exact ⟨j, by omega, (ib j).mpr hbj, fun i hi1 hi2 => (ia i).mpr (ha i (by omega) hi2)⟩
  | sSince a b ia ib =>
    simp only [fromStrict, LinearWords.holds, StrictLinear.sholds]
    constructor
    · rintro ⟨hk, j, hj, hbj, ha⟩
      exact ⟨j, by omega, (ib j).mp hbj, fun i hi1 hi2 => (ia i).mp (ha i hi1 (by omega))⟩
    · rintro ⟨j, hj, hbj, ha⟩
      exact ⟨by omega, j, by omega, (ib j).mpr hbj, fun i hi1 hi2 => (ia i).mpr (ha i hi1 (by omega))⟩

/-! ### 7. Main Exported Theorems -/

/-- Gabbay's separation theorem on `Formula n`: every linear formula `f` is word-equivalent
    at all positions to a `SeparatedFormula` `g` using only atoms occurring in `f`. -/
theorem linear_separation {f : F} (hLin : Linear f) :
    ∃ g : F, SeparatedFormula g ∧
      (∀ p ∈ LinearWords.atoms g, p ∈ LinearWords.atoms f) ∧
      (∀ w k, LinearWords.holds w f k ↔ LinearWords.holds w g k) := by
  let P : Nat → Prop := fun p => p ∈ LinearWords.atoms f
  have hA : StrictLinear.AtomsIn P (toStrict f) := toStrict_atomsIn hLin (fun _ h => h)
  obtain ⟨s, hsSep, hsA, hsEq⟩ := StrictLinear.separate (toStrict f) hA
  refine ⟨fromStrict s, fromStrict_separated hsSep, fromStrict_atomsIn hsA, fun w k => ?_⟩
  rw [toStrict_holds w hLin k, hsEq w k, ← fromStrict_holds w s k]

/-- Provable equivalence version of Gabbay's separation theorem under any atom substitution. -/
theorem linear_separation_proves {f : F} (hLin : Linear f) (img : Nat → F) :
    ∃ g : F, SeparatedFormula g ∧
      (∀ p ∈ LinearWords.atoms g, p ∈ LinearWords.atoms f) ∧
      Proves (iffF (f.subst img) (g.subst img)) := by
  obtain ⟨g, hgSep, hgAtoms, hgEq⟩ := linear_separation hLin
  refine ⟨g, hgSep, hgAtoms, ?_⟩
  have hIffLin : Linear (iffF f g) := .conj (.neg (.conj hLin (.neg hgSep.linear))) (.neg (.conj hgSep.linear (.neg hLin)))
  have hSub : (iffF f g).subst img = iffF (f.subst img) (g.subst img) := by
    simp [iffF, imp, Expr.subst]
  rw [← hSub]
  apply proves_subst_of_word_valid hIffLin
  intro w k
  simp only [iffF, imp, LinearWords.holds]
  have h := hgEq w k
  exact ⟨fun ⟨hf, hng⟩ => hng (h.mp hf), fun ⟨hg, hnf⟩ => hnf (h.mpr hg)⟩

/-- Appendix A.3 consequence: every linear formula `f` is equivalent at position `0`
    to a pure-future formula `f0` (`PastMonitor.Future f0`) using only atoms occurring in `f`. -/
theorem pureFutureAtZero {f : F} (hLin : Linear f) :
    ∃ f0 : F, PastMonitor.Future f0 ∧
      (∀ p ∈ LinearWords.atoms f0, p ∈ LinearWords.atoms f) ∧
      (∀ w, LinearWords.holds w f 0 ↔ LinearWords.holds w f0 0) := by
  let P : Nat → Prop := fun p => p ∈ LinearWords.atoms f
  have hA : StrictLinear.AtomsIn P (toStrict f) := toStrict_atomsIn hLin (fun _ h => h)
  obtain ⟨s, hsSep, hsA, hsEq⟩ := StrictLinear.separate (toStrict f) hA
  let s0 := StrictLinear.evalPastAtZero s
  refine ⟨fromStrict s0,
    fromStrict_future (StrictLinear.evalPastAtZero_pureFuture hsSep),
    fromStrict_atomsIn (StrictLinear.evalPastAtZero_atomsIn hsA),
    fun w => ?_⟩
  rw [toStrict_holds w hLin 0, hsEq w 0, StrictLinear.evalPastAtZero_sholds w, ← fromStrict_holds w s0 0]

end Bridge

end ATLstarPast.LinearSeparation
