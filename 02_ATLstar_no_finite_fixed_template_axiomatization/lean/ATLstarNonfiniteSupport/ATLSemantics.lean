import ATLstarNonfiniteSupport.ATLCore

/-! State formulas, path suffixes, and semantic forms of Boolean and temporal operators. -/

namespace ATLstarNonfinite.ATL

universe u

namespace Formula
variable {n : Nat}

/-- State-formula images preserve the state-formula subclass. -/
theorem subst_isState (image : Nat → Formula n)
    (himage : ∀ p, (image p).isState = true) (a : Formula n) :
    a.isState = true → (a.subst image).isState = true := by
  induction a with
  | atom p => intro _; exact himage p
  | bot => intro _; rfl
  | neg a ih => exact ih
  | conj a b iha ihb =>
    intro h
    have hab : a.isState = true ∧ b.isState = true := by
      simpa only [isState, Bool.and_eq_true] using h
    change ((a.subst image).isState && (b.subst image).isState) = true
    rw [iha hab.1, ihb hab.2]
    rfl
  | can c a ih => intro _; rfl
  | nextTime a ih => intro h; cases h
  | untilF a b iha ihb => intro h; cases h
end Formula

namespace CGS
variable {n : Nat} (M : CGS.{u} n)

open Formula

/-- Removing a finite prefix of a legal path leaves a legal path. -/
def suffix (w : M.Path) (offset : Nat) : M.Path :=
  ⟨fun k => w.val (offset + k), fun k => by
    simpa only [Nat.add_assoc] using w.property (offset + k)⟩

/-- Truth of a state formula depends only on the current state.
The two occurrences may be on different paths and at different positions. -/
theorem holds_state_congr (a : Formula n) :
    a.isState = true → ∀ (w v : M.Path) (k l : Nat), w.val k = v.val l →
      (M.Holds a w k ↔ M.Holds a v l) := by
  induction a with
  | atom p =>
    intro _ w v k l heq
    change M.value p (w.val k) ↔ M.value p (v.val l)
    rw [heq]
  | bot => intro _ w v k l _; exact Iff.rfl
  | neg a ih =>
    intro h w v k l heq
    change (¬ M.Holds a w k) ↔ (¬ M.Holds a v l)
    exact not_congr (ih h w v k l heq)
  | conj a b iha ihb =>
    intro h w v k l heq
    have hab : a.isState = true ∧ b.isState = true := by
      simpa only [Formula.isState, Bool.and_eq_true] using h
    change (M.Holds a w k ∧ M.Holds b w k) ↔
      (M.Holds a v l ∧ M.Holds b v l)
    exact and_congr (iha hab.1 w v k l heq) (ihb hab.2 w v k l heq)
  | can c a ih =>
    intro _ w v k l heq
    simp only [Holds, heq]
  | nextTime a ih => intro h; cases h
  | untilF a b iha ihb => intro h; cases h

/-- Interpreting a formula on a suffix agrees with shifting its original position. -/
theorem holds_suffix (a : Formula n) :
    ∀ (w : M.Path) (offset k : Nat),
      M.Holds a (M.suffix w offset) k ↔ M.Holds a w (offset + k) := by
  induction a with
  | atom p => intro w offset k; exact Iff.rfl
  | bot => intro w offset k; exact Iff.rfl
  | neg a ih =>
    intro w offset k
    change (¬ M.Holds a (M.suffix w offset) k) ↔ (¬ M.Holds a w (offset + k))
    exact not_congr (ih w offset k)
  | conj a b iha ihb =>
    intro w offset k
    change (M.Holds a (M.suffix w offset) k ∧ M.Holds b (M.suffix w offset) k) ↔
      (M.Holds a w (offset + k) ∧ M.Holds b w (offset + k))
    exact and_congr (iha w offset k) (ihb w offset k)
  | can c a ih => intro w offset k; exact Iff.rfl
  | nextTime a ih =>
    intro w offset k
    change M.Holds a (M.suffix w offset) (k + 1) ↔ M.Holds a w (offset + k + 1)
    simpa only [Nat.add_assoc] using ih w offset (k + 1)
  | untilF a b iha ihb =>
    intro w offset k
    change (∃ t, k ≤ t ∧ M.Holds b (M.suffix w offset) t ∧
      ∀ j, k ≤ j → j < t → M.Holds a (M.suffix w offset) j) ↔
      (∃ t, offset + k ≤ t ∧ M.Holds b w t ∧
        ∀ j, offset + k ≤ j → j < t → M.Holds a w j)
    constructor
    · rintro ⟨t, hkt, hb, ha⟩
      refine ⟨offset + t, by omega, (ihb w offset t).mp hb, ?_⟩
      intro j hj hjt
      have heq : offset + (j - offset) = j := by omega
      have h := (iha w offset (j - offset)).mp (ha (j - offset) (by omega) (by omega))
      simpa only [heq] using h
    · rintro ⟨t, hkt, hb, ha⟩
      have heq : offset + (t - offset) = t := by omega
      refine ⟨t - offset, by omega, ?_, ?_⟩
      · apply (ihb w offset (t - offset)).mpr
        simpa only [heq] using hb
      · intro j hj hjt
        exact (iha w offset j).mpr (ha (offset + j) (by omega) (by omega))

theorem holds_top (w : M.Path) (k : Nat) : M.Holds top w k := by
  change ¬ False
  intro h
  exact h

theorem holds_neg (a : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (neg a) w k ↔ ¬ M.Holds a w k := Iff.rfl

theorem holds_conj (a b : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (conj a b) w k ↔ (M.Holds a w k ∧ M.Holds b w k) := Iff.rfl

theorem holds_imp (a b : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (imp a b) w k ↔ (M.Holds a w k → M.Holds b w k) := by
  classical
  change (¬ (M.Holds a w k ∧ ¬ M.Holds b w k)) ↔ _
  constructor
  · intro h ha
    apply Classical.byContradiction
    intro hb
    exact h ⟨ha, hb⟩
  · intro h hab
    exact hab.2 (h hab.1)

theorem holds_disj (a b : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (disj a b) w k ↔ (M.Holds a w k ∨ M.Holds b w k) := by
  classical
  change (¬ (¬ M.Holds a w k ∧ ¬ M.Holds b w k)) ↔ _
  constructor
  · intro h
    by_cases ha : M.Holds a w k
    · exact Or.inl ha
    · have hb : M.Holds b w k := by
        apply Classical.byContradiction
        intro hb
        exact h ⟨ha, hb⟩
      exact Or.inr hb
  · intro h hn
    rcases h with ha | hb
    · exact hn.1 ha
    · exact hn.2 hb

theorem holds_eventually (a : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (eventually a) w k ↔ ∃ t, k ≤ t ∧ M.Holds a w t := by
  constructor
  · rintro ⟨t, hkt, ht, _⟩
    exact ⟨t, hkt, ht⟩
  · rintro ⟨t, hkt, ht⟩
    refine ⟨t, hkt, ht, ?_⟩
    intro j _ _
    exact M.holds_top w j

theorem holds_always (a : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (always a) w k ↔ ∀ t, k ≤ t → M.Holds a w t := by
  classical
  change (¬ M.Holds (eventually (neg a)) w k) ↔ _
  rw [M.holds_eventually]
  constructor
  · intro h t hkt
    apply Classical.byContradiction
    intro ht
    exact h ⟨t, hkt, ht⟩
  · intro h hex
    rcases hex with ⟨t, hkt, ht⟩
    exact ht (h t hkt)

end CGS

end ATLstarNonfinite.ATL
