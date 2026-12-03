import ATLstarMain

/-! Semantic infrastructure for the existing ATL* model.
No game-theoretic determinacy or completeness result is assumed here. -/
namespace ATLstar

universe u

namespace Formula
variable {n : Nat}

/-- Simultaneous substitution by the original letters is the identity. -/
theorem subst_id (a : Formula n) : a.subst atom = a := by
  induction a with
  | atom p => rfl
  | bot => rfl
  | neg a ih => simp only [subst, ih]
  | conj a b iha ihb => simp only [subst, iha, ihb]
  | can c a ih => simp only [subst, ih]
  | nextTime a ih => simp only [subst, ih]
  | untilF a b iha ihb => simp only [subst, iha, ihb]

/-- The second substitution acts on the images of the first substitution. -/
theorem subst_comp (first second : Nat → Formula n) (a : Formula n) :
    (a.subst first).subst second = a.subst (fun p => (first p).subst second) := by
  induction a with
  | atom p => rfl
  | bot => rfl
  | neg a ih => simp only [subst, ih]
  | conj a b iha ihb => simp only [subst, iha, ihb]
  | can c a ih => simp only [subst, ih]
  | nextTime a ih => simp only [subst, ih]
  | untilF a b iha ihb => simp only [subst, iha, ihb]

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

theorem holds_iff (a b : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (iffF a b) w k ↔ (M.Holds a w k ↔ M.Holds b w k) := by
  change (M.Holds (imp a b) w k ∧ M.Holds (imp b a) w k) ↔ _
  rw [M.holds_imp, M.holds_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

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

/-- The semantic unfolding law for strong Until, including the current-state case. -/
theorem holds_until_unfold (a b : Formula n) (w : M.Path) (k : Nat) :
    M.Holds (untilF a b) w k ↔
      (M.Holds b w k ∨ (M.Holds a w k ∧ M.Holds (untilF a b) w (k + 1))) := by
  constructor
  · rintro ⟨t, hkt, hb, ha⟩
    by_cases heq : t = k
    · subst t
      exact Or.inl hb
    · refine Or.inr ⟨ha k (Nat.le_refl k) (by omega), ?_⟩
      exact ⟨t, by omega, hb, fun j hj hjt => ha j (by omega) hjt⟩
  · intro h
    rcases h with hb | ⟨ha, t, hkt, hb, hab⟩
    · refine ⟨k, Nat.le_refl k, hb, ?_⟩
      intro j hj hjt
      omega
    · refine ⟨t, by omega, hb, ?_⟩
      intro j hj hjt
      by_cases heq : j = k
      · subst j
        exact ha
      · exact hab j (by omega) hjt
end CGS

open Formula

variable {n : Nat}

/-- Semantic modus ponens applies to state and path formulas alike. -/
theorem valid_mp {a b : Formula n} (ha : Valid.{u} a) (hab : Valid.{u} (imp a b)) :
    Valid.{u} b := by
  intro M w k
  exact (M.holds_imp a b w k).mp (hab M w k) (ha M w k)

/-- Necessitation for the temporal G operator. -/
theorem valid_necG {a : Formula n} (ha : Valid.{u} a) : Valid.{u} (always a) := by
  intro M w k
  exact (M.holds_always a w k).mpr (fun t _ => ha M w t)

theorem valid_p1 (a b : Formula n) : Valid.{u} (imp a (imp b a)) := by
  intro M w k
  simp only [CGS.holds_imp]
  exact fun ha _ => ha

theorem valid_p2 (a b d : Formula n) :
    Valid.{u} (imp (imp a (imp b d)) (imp (imp a b) (imp a d))) := by
  intro M w k
  simp only [CGS.holds_imp]
  exact fun had hab ha => had ha (hab ha)

theorem valid_p3 (a d : Formula n) : Valid.{u} (imp (imp a d) (imp (imp (neg a) d) d)) := by
  classical
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_neg]
  intro had hnad
  by_cases ha : M.Holds a w k
  · exact had ha
  · exact hnad ha

theorem valid_p4 : Valid.{u} (top : Formula n) := fun M w k => M.holds_top w k

theorem valid_p5 (a : Formula n) : Valid.{u} (imp a (neg (neg a))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_neg]
  exact fun ha hna => hna ha

theorem valid_p6 (a b : Formula n) : Valid.{u} (imp a (imp b (conj a b))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_conj]
  exact fun ha hb => ⟨ha, hb⟩

theorem valid_p7 (a b : Formula n) : Valid.{u} (imp (neg a) (neg (conj a b))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_neg, CGS.holds_conj]
  exact fun hna hab => hna hab.1

theorem valid_p8 (a b : Formula n) : Valid.{u} (imp (neg b) (neg (conj a b))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_neg, CGS.holds_conj]
  exact fun hnb hab => hnb hab.2

theorem valid_t1 (a : Formula n) :
    Valid.{u} (iffF (eventually (neg (neg a))) (eventually a)) := by
  classical
  intro M w k
  simp [CGS.holds_iff, CGS.holds_eventually, CGS.holds_neg]

theorem valid_t2 (a : Formula n) : Valid.{u} (iffF (nextTime (neg a)) (neg (nextTime a))) := by
  intro M w k
  apply (M.holds_iff _ _ w k).mpr
  exact Iff.rfl

theorem valid_t3 (a b : Formula n) :
    Valid.{u} (imp (nextTime (imp a b)) (imp (nextTime a) (nextTime b))) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  intro hab
  apply (M.holds_imp _ _ w k).mpr
  change M.Holds a w (k + 1) → M.Holds b w (k + 1)
  exact (M.holds_imp a b w (k + 1)).mp hab

theorem valid_t4 (a b : Formula n) :
    Valid.{u} (imp (always (imp a b)) (imp (always a) (always b))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_always]
  intro hab ha t hkt
  exact hab t hkt (ha t hkt)

theorem valid_t5 (a : Formula n) :
    Valid.{u} (imp (always a) (andList [a, nextTime a, nextTime (always a)])) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  intro h
  have hall := (M.holds_always a w k).mp h
  change M.Holds a w k ∧ M.Holds a w (k + 1) ∧ M.Holds (always a) w (k + 1)
  refine ⟨hall k (Nat.le_refl k), hall (k + 1) (by omega), ?_⟩
  exact (M.holds_always a w (k + 1)).mpr (fun t ht => hall t (by omega))

theorem valid_t6 (a : Formula n) :
    Valid.{u} (imp (always (imp a (nextTime a))) (imp a (always a))) := by
  intro M w k
  simp only [CGS.holds_imp, CGS.holds_always]
  intro hstep hk t hkt
  have advance : ∀ d, M.Holds a w (k + d) := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using hk
    | succ d ih =>
      have h : M.Holds a w (k + d + 1) := hstep (k + d) (by omega) ih
      simpa only [Nat.add_succ] using h
  have heq : k + (t - k) = t := by omega
  simpa only [heq] using advance (t - k)

theorem valid_t7 (a b : Formula n) :
    Valid.{u} (iffF (untilF a b) (disj b (conj a (nextTime (untilF a b))))) := by
  intro M w k
  apply (M.holds_iff _ _ w k).mpr
  rw [M.holds_disj, M.holds_conj]
  exact M.holds_until_unfold a b w k

theorem valid_t8 (a b : Formula n) : Valid.{u} (imp (untilF a b) (eventually b)) := by
  intro M w k
  apply (M.holds_imp _ _ w k).mpr
  rintro ⟨t, hkt, hb, _⟩
  exact (M.holds_eventually b w k).mpr ⟨t, hkt, hb⟩

/-- The already-covered fragment of the actual axiom expander. -/
def AxiomTag.isElementary : AxiomTag → Bool
  | .p1 | .p2 | .p3 | .p4 | .p5 | .p6 | .p7 | .p8
  | .t1 | .t2 | .t3 | .t4 | .t5 | .t6 | .t7 | .t8 => true
  | _ => false

/-- Connect the sixteen semantic schema proofs to `axiomInstance` itself. -/
theorem elementary_axiom_valid (tag : AxiomTag) (a b d : Formula n)
    (c e : Coalition n) {f : Formula n}
    (htag : tag.isElementary = true) (h : axiomInstance tag a b d c e = some f) :
    Valid.{u} f := by
  cases tag <;> simp [AxiomTag.isElementary] at htag
  all_goals
    simp only [axiomInstance, Option.some.injEq] at h
    subst f
  · exact valid_p1 a b
  · exact valid_p2 a b d
  · exact valid_p3 a d
  · exact valid_p4
  · exact valid_p5 a
  · exact valid_p6 a b
  · exact valid_p7 a b
  · exact valid_p8 a b
  · exact valid_t1 a
  · exact valid_t2 a
  · exact valid_t3 a b
  · exact valid_t4 a b
  · exact valid_t5 a
  · exact valid_t6 a
  · exact valid_t7 a b
  · exact valid_t8 a b

end ATLstar
