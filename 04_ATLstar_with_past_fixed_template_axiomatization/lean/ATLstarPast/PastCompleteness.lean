import ATLstarPast.AperiodicAutomata

/-! Section 12 & Main Theorem 1.1 of the paper:
    - Inside-out Gabbay separation and past-state normalization (`PastNormalized`, `normalize_formula`)
    - Fresh proposition recording `r_τ`, original-language flattening `flatten` (`γ^♭`),
      and Table 1 initial/step guard formulas `I` and `Δ`
    - Lemma 12.1 (`guard_valid`): validity reduction `(I ∧ AG Δ) → AG γ^♭`
    - Theorem 12.2 (`weak_completeness`): unconditional weak completeness of `\sys` on the full
      `ATL*_lp` language under history-preserving semantics
    - Unconditional `Calculus.StateRealization`
    - Main Theorem 1.1 (`main_theorem`): soundness, original-language standard completeness,
      and full past-language completeness of `\sys`. -/
namespace ATLstarPast.PastCompleteness

open Expr Calculus BooleanReasoning TemporalDerivations OneStep LinearWords LinearCompleteness
open OriginAndPastState LinearSeparation AperiodicPast AperiodicDMA AperiodicAutomata
open TruthAndOrigComplete

universe u

section Normalization
variable {n : Nat}
local notation "F" => Formula n

/-! ### 1. Section 12.1: Past-Normalized Formulas & Inside-Out Separation -/

/-- A formula is `PastNormalized` if every `previous` and `since` occurs only as a stateified
    past test `allPaths (previous χ)` or `allPaths (since χ η)` on normalized state operands. -/
inductive PastNormalized : F → Prop where
  | atom (p : Nat) : PastNormalized (.atom p)
  | bot : PastNormalized .bot
  | neg {a} : PastNormalized a → PastNormalized (.neg a)
  | conj {a b} : PastNormalized a → PastNormalized b → PastNormalized (.conj a b)
  | nextTime {a} : PastNormalized a → PastNormalized (.nextTime a)
  | untilF {a b} : PastNormalized a → PastNormalized b → PastNormalized (.untilF a b)
  | can (C : Coalition n) {a} : PastNormalized a → PastNormalized (.can C a)
  | stateY {a} : Formula.isState a = true → PastNormalized a → PastNormalized (allPaths (.previous a))
  | stateS {a b} : Formula.isState a = true → Formula.isState b = true →
      PastNormalized a → PastNormalized b → PastNormalized (allPaths (.since a b))

theorem not_pastNormalized_previous (a : F) : ¬ PastNormalized (.previous a) := by
  intro h; cases h

theorem not_pastNormalized_since (a b : F) : ¬ PastNormalized (.since a b) := by
  intro h; cases h

/-- Strategic nesting depth of a formula. -/
def canDepth : F → Nat
  | .atom _ => 0
  | .bot => 0
  | .neg a => canDepth a
  | .conj a b => max (canDepth a) (canDepth b)
  | .nextTime a => canDepth a
  | .untilF a b => max (canDepth a) (canDepth b)
  | .previous a => canDepth a
  | .since a b => max (canDepth a) (canDepth b)
  | .can _ a => canDepth a + 1

/-- Substitution congruence for any `Linear` pattern: if `img1 i ↔ img2 i` is provable for all `i`,
    then `pat.subst img1 ↔ pat.subst img2` is provable. -/
theorem proves_subst_iff {pat : F} (hLin : Linear pat) {img1 img2 : Nat → F}
    (hEq : ∀ i, Proves (iffF (img1 i) (img2 i))) :
    Proves (iffF (pat.subst img1) (pat.subst img2)) := by
  induction hLin with
  | atom p => exact hEq p
  | bot => exact tautology _ (by simp [Expr.subst])
  | neg _ ih => exact proves_iff_neg ih
  | conj _ _ ia ib => exact proves_iff_conj ia ib
  | next _ ih => exact mapX_iff ih
  | untilCase _ _ ia ib => exact mapUntil_iff ia ib
  | previous _ ih => exact mapY_iff ih
  | since _ _ ia ib => exact mapSince_iff ia ib

/-- Extract the maximal linear shell of any formula, replacing every top-level `atom p` and
    `can C a` by fresh linear atom indices mapped into `inputs`. -/
def extractLinear : F → List F × F
  | .atom p => ([.atom p], .atom 0)
  | .bot => ([], .bot)
  | .neg a =>
    let r := extractLinear a
    (r.1, .neg r.2)
  | .conj a b =>
    let ra := extractLinear a
    let rb := extractLinear b
    (ra.1 ++ rb.1, .conj ra.2 (shiftAtoms ra.1.length rb.2))
  | .nextTime a =>
    let r := extractLinear a
    (r.1, .nextTime r.2)
  | .untilF a b =>
    let ra := extractLinear a
    let rb := extractLinear b
    (ra.1 ++ rb.1, .untilF ra.2 (shiftAtoms ra.1.length rb.2))
  | .previous a =>
    let r := extractLinear a
    (r.1, .previous r.2)
  | .since a b =>
    let ra := extractLinear a
    let rb := extractLinear b
    (ra.1 ++ rb.1, .since ra.2 (shiftAtoms ra.1.length rb.2))
  | .can C a => ([.can C a], .atom 0)

theorem shiftAtoms_linear (offset : Nat) {f : F} (h : Linear f) :
    Linear (shiftAtoms offset f) := by
  induction h with
  | atom p => exact .atom (p + offset)
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib
  | next _ ih => exact .next ih
  | untilCase _ _ ia ib => exact .untilCase ia ib
  | previous _ ih => exact .previous ih
  | since _ _ ia ib => exact .since ia ib

theorem shiftAtoms_atoms (offset : Nat) (f : F) (p : Nat) :
    p ∈ LinearWords.atoms (shiftAtoms offset f) →
      ∃ q ∈ LinearWords.atoms f, p = q + offset := by
  induction f with
  | atom q =>
    intro hp
    simp only [shiftAtoms, LinearWords.atoms, List.mem_singleton] at hp ⊢
    exact ⟨q, rfl, hp⟩
  | bot => intro hp; simp [shiftAtoms, LinearWords.atoms] at hp
  | neg a ih | nextTime a ih | previous a ih | can _ a ih => exact ih
  | conj a b ia ib | untilF a b ia ib | since a b ia ib =>
    intro hp
    simp only [shiftAtoms, LinearWords.atoms, List.mem_append] at hp
    rcases hp with h1 | h2
    · obtain ⟨q, hq, rfl⟩ := ia h1; exact ⟨q, List.mem_append_left _ hq, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := ib h2; exact ⟨q, List.mem_append_right _ hq, rfl⟩

theorem subst_congr_atoms {f : F} (hLin : Linear f) {img1 img2 : Nat → F}
    (h : ∀ p ∈ LinearWords.atoms f, img1 p = img2 p) :
    f.subst img1 = f.subst img2 := by
  induction hLin with
  | atom p => exact h p (by simp [LinearWords.atoms])
  | bot => rfl
  | neg _ ih => exact congrArg Expr.neg (ih h)
  | conj _ _ ia ib =>
    simp only [Expr.subst]
    rw [ia fun p hp => h p (List.mem_append_left _ hp), ib fun p hp => h p (List.mem_append_right _ hp)]
  | next _ ih => exact congrArg Expr.nextTime (ih h)
  | untilCase _ _ ia ib =>
    simp only [Expr.subst]
    rw [ia fun p hp => h p (List.mem_append_left _ hp), ib fun p hp => h p (List.mem_append_right _ hp)]
  | previous _ ih => exact congrArg Expr.previous (ih h)
  | since _ _ ia ib =>
    simp only [Expr.subst]
    rw [ia fun p hp => h p (List.mem_append_left _ hp), ib fun p hp => h p (List.mem_append_right _ hp)]

theorem extractLinear_spec (f : F) :
    let r := extractLinear f
    Linear r.2 ∧
    (∀ p ∈ LinearWords.atoms r.2, p < r.1.length) ∧
    (∀ g ∈ r.1, (∃ p, g = .atom p) ∨ (∃ C a, g = .can C a ∧ canDepth a < canDepth f)) ∧
    r.2.subst (fun i => r.1.getD i .bot) = f := by
  induction f with
  | atom p =>
    refine ⟨.atom 0, ?_, ?_, rfl⟩
    · intro q hq; simp [extractLinear, LinearWords.atoms] at hq ⊢; omega
    · intro g hg; simp [extractLinear] at hg; exact Or.inl ⟨p, hg⟩
  | bot =>
    refine ⟨.bot, ?_, ?_, rfl⟩
    · intro q hq; simp [extractLinear, LinearWords.atoms] at hq
    · intro g hg; simp [extractLinear] at hg
  | neg a ih =>
    obtain ⟨hL, hB, hIn, hSub⟩ := ih
    exact ⟨.neg hL, hB, hIn, congrArg Expr.neg hSub⟩
  | nextTime a ih =>
    obtain ⟨hL, hB, hIn, hSub⟩ := ih
    exact ⟨.next hL, hB, hIn, congrArg Expr.nextTime hSub⟩
  | previous a ih =>
    obtain ⟨hL, hB, hIn, hSub⟩ := ih
    exact ⟨.previous hL, hB, hIn, congrArg Expr.previous hSub⟩
  | conj a b iha ihb =>
    obtain ⟨hLa, hBa, hIna, hSuba⟩ := iha
    obtain ⟨hLb, hBb, hInb, hSubb⟩ := ihb
    refine ⟨.conj hLa (shiftAtoms_linear _ hLb), ?_, ?_, ?_⟩
    · intro p hp
      simp only [extractLinear, LinearWords.atoms, List.mem_append, List.length_append] at hp ⊢
      rcases hp with h1 | h2
      · have := hBa p h1; omega
      · obtain ⟨q, hq, rfl⟩ := shiftAtoms_atoms _ _ p h2
        have := hBb q hq; omega
    · intro g hg
      simp only [extractLinear, List.mem_append] at hg
      rcases hg with h1 | h2
      · rcases hIna g h1 with hp | ⟨C, x, rfl, hd⟩
        · exact Or.inl hp
        · exact Or.inr ⟨C, x, rfl, by simp [canDepth]; omega⟩
      · rcases hInb g h2 with hp | ⟨C, x, rfl, hd⟩
        · exact Or.inl hp
        · exact Or.inr ⟨C, x, rfl, by simp [canDepth]; omega⟩
    · simp only [extractLinear, Expr.subst, subst_shiftAtoms]
      congr 1
      · exact (subst_congr_atoms hLa fun p hp => by
          simp [List.getD, List.getElem?_append_left (hBa p hp)]).trans hSuba
      · exact (subst_congr_atoms hLb fun p hp => by
          simp [List.getD, List.getElem?_append_right (Nat.le_add_left _ _)]).trans hSubb
  | untilF a b iha ihb =>
    obtain ⟨hLa, hBa, hIna, hSuba⟩ := iha
    obtain ⟨hLb, hBb, hInb, hSubb⟩ := ihb
    refine ⟨.untilCase hLa (shiftAtoms_linear _ hLb), ?_, ?_, ?_⟩
    · intro p hp
      simp only [extractLinear, LinearWords.atoms, List.mem_append, List.length_append] at hp ⊢
      rcases hp with h1 | h2
      · have := hBa p h1; omega
      · obtain ⟨q, hq, rfl⟩ := shiftAtoms_atoms _ _ p h2
        have := hBb q hq; omega
    · intro g hg
      simp only [extractLinear, List.mem_append] at hg
      rcases hg with h1 | h2
      · rcases hIna g h1 with hp | ⟨C, x, rfl, hd⟩
        · exact Or.inl hp
        · exact Or.inr ⟨C, x, rfl, by simp [canDepth]; omega⟩
      · rcases hInb g h2 with hp | ⟨C, x, rfl, hd⟩
        · exact Or.inl hp
        · exact Or.inr ⟨C, x, rfl, by simp [canDepth]; omega⟩
    · simp only [extractLinear, Expr.subst, subst_shiftAtoms]
      congr 1
      · exact (subst_congr_atoms hLa fun p hp => by
          simp [List.getD, List.getElem?_append_left (hBa p hp)]).trans hSuba
      · exact (subst_congr_atoms hLb fun p hp => by
          simp [List.getD, List.getElem?_append_right (Nat.le_add_left _ _)]).trans hSubb
  | since a b iha ihb =>
    obtain ⟨hLa, hBa, hIna, hSuba⟩ := iha
    obtain ⟨hLb, hBb, hInb, hSubb⟩ := ihb
    refine ⟨.since hLa (shiftAtoms_linear _ hLb), ?_, ?_, ?_⟩
    · intro p hp
      simp only [extractLinear, LinearWords.atoms, List.mem_append, List.length_append] at hp ⊢
      rcases hp with h1 | h2
      · have := hBa p h1; omega
      · obtain ⟨q, hq, rfl⟩ := shiftAtoms_atoms _ _ p h2
        have := hBb q hq; omega
    · intro g hg
      simp only [extractLinear, List.mem_append] at hg
      rcases hg with h1 | h2
      · rcases hIna g h1 with hp | ⟨C, x, rfl, hd⟩
        · exact Or.inl hp
        · exact Or.inr ⟨C, x, rfl, by simp [canDepth]; omega⟩
      · rcases hInb g h2 with hp | ⟨C, x, rfl, hd⟩
        · exact Or.inl hp
        · exact Or.inr ⟨C, x, rfl, by simp [canDepth]; omega⟩
    · simp only [extractLinear, Expr.subst, subst_shiftAtoms]
      congr 1
      · exact (subst_congr_atoms hLa fun p hp => by
          simp [List.getD, List.getElem?_append_left (hBa p hp)]).trans hSuba
      · exact (subst_congr_atoms hLb fun p hp => by
          simp [List.getD, List.getElem?_append_right (Nat.le_add_left _ _)]).trans hSubb
  | can C a =>
    refine ⟨.atom 0, ?_, ?_, rfl⟩
    · intro q hq; simp [extractLinear, LinearWords.atoms] at hq ⊢; omega
    · intro g hg; simp [extractLinear] at hg
      exact Or.inr ⟨C, a, hg, by simp [canDepth]⟩

/-- Any pure-future formula substituted with `PastNormalized` formulas is `PastNormalized`. -/
theorem future_subst_pastNormalized {pat : F} (hf : PastMonitor.Future pat) {img : Nat → F}
    (hImg : ∀ i, PastNormalized (img i)) :
    PastNormalized (pat.subst img) := by
  induction hf with
  | atom p => exact hImg p
  | bot => exact .bot
  | neg _ ih => exact .neg ih
  | conj _ _ ia ib => exact .conj ia ib
  | next _ ih => exact .nextTime ih
  | untilCase _ _ ia ib => exact .untilF ia ib

/-- Any pure-past formula substituted with `PastNormalized` state formulas is provably equivalent
    to a `PastNormalized` STATE formula! -/
theorem purePast_subst_normalize {pat : F} (hp : PurePast pat) {img : Nat → F}
    (hState : ∀ i, Formula.isState (img i) = true) (hNorm : ∀ i, PastNormalized (img i)) :
    ∃ g : F, Formula.isState g = true ∧ PastNormalized g ∧ Proves (iffF (pat.subst img) g) := by
  induction hp with
  | atom p => exact ⟨img p, hState p, hNorm p, tautology _ (by simp [Expr.subst])⟩
  | bot => exact ⟨.bot, rfl, .bot, tautology _ (by simp [Expr.subst])⟩
  | neg _ ih =>
    obtain ⟨g, hS, hN, hEq⟩ := ih
    exact ⟨.neg g, hS, .neg hN, proves_iff_neg hEq⟩
  | both _ _ ia ib =>
    obtain ⟨g1, hS1, hN1, hEq1⟩ := ia
    obtain ⟨g2, hS2, hN2, hEq2⟩ := ib
    exact ⟨.conj g1 g2, by simp only [Formula.isState, Expr.isState] at hS1 hS2 ⊢; simp [hS1, hS2],
      .conj hN1 hN2, proves_iff_conj hEq1 hEq2⟩
  | prior _ ih =>
    obtain ⟨g, hS, hN, hEq⟩ := ih
    refine ⟨allPaths (.previous g), rfl, .stateY hS hN, ?_⟩
    exact iff_trans (mapY_iff hEq) (iff_symm (stateY_iff ⟨g, hS⟩))
  | since _ _ ia ib =>
    obtain ⟨g1, hS1, hN1, hEq1⟩ := ia
    obtain ⟨g2, hS2, hN2, hEq2⟩ := ib
    refine ⟨allPaths (.since g1 g2), rfl, .stateS hS1 hS2 hN1 hN2, ?_⟩
    exact iff_trans (mapSince_iff hEq1 hEq2) (iff_symm (stateS_iff ⟨g1, hS1⟩ ⟨g2, hS2⟩))

/-- Any separated formula substituted with `PastNormalized` state formulas is provably equivalent
    to a `PastNormalized` formula! -/
theorem separated_subst_normalize {pat : F} (hSep : SeparatedFormula pat) {img : Nat → F}
    (hState : ∀ i, Formula.isState (img i) = true) (hNorm : ∀ i, PastNormalized (img i)) :
    ∃ g : F, PastNormalized g ∧ Proves (iffF (pat.subst img) g) := by
  induction hSep with
  | @fut a hf => exact ⟨a.subst img, future_subst_pastNormalized hf hNorm, tautology _ (by simp)⟩
  | past hp =>
    obtain ⟨g, _, hN, hEq⟩ := purePast_subst_normalize hp hState hNorm
    exact ⟨g, hN, hEq⟩
  | neg _ ih =>
    obtain ⟨g, hN, hEq⟩ := ih
    exact ⟨.neg g, .neg hN, proves_iff_neg hEq⟩
  | conj _ _ ia ib =>
    obtain ⟨g1, hN1, hEq1⟩ := ia
    obtain ⟨g2, hN2, hEq2⟩ := ib
    exact ⟨.conj g1 g2, .conj hN1 hN2, proves_iff_conj hEq1 hEq2⟩

/-- Section 12.1 Main Normalization Theorem: every formula `f : Formula n` is provably equivalent
    to a `PastNormalized` formula `γ` (by inside-out Gabbay separation and past-stateification). -/
theorem normalize_formula (f : F) :
    ∃ g : F, PastNormalized g ∧ Proves (iffF f g) := by
  classical
  have hByDepth : ∀ d : Nat, ∀ f : F, canDepth f ≤ d →
      ∃ g : F, PastNormalized g ∧ Proves (iffF f g) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro f hdf
      let r := extractLinear f
      obtain ⟨hLin, _, hInputs, hSub⟩ := extractLinear_spec f
      have hNormEach : ∀ i : Nat, ∃ s : F, Formula.isState s = true ∧ PastNormalized s ∧
          Proves (iffF (r.1.getD i .bot) s) := by
        intro i
        unfold List.getD
        cases hGet : r.1[i]? with
        | none => exact ⟨.bot, rfl, .bot, tautology _ (by simp)⟩
        | some g =>
          have hgMem : g ∈ r.1 := List.mem_of_getElem? hGet
          rcases hInputs g hgMem with ⟨p, rfl⟩ | ⟨C, a, rfl, hda⟩
          · exact ⟨.atom p, rfl, .atom p, tautology _ (by simp)⟩
          · obtain ⟨a', hNormA', hEqA⟩ := ih (canDepth a) (by omega) a (Nat.le_refl _)
            exact ⟨.can C a', rfl, .can C hNormA', mapOp_iff .direct C hEqA⟩
      let normImg (i : Nat) : F := Classical.choose (hNormEach i)
      have hNormSpec : ∀ i, Formula.isState (normImg i) = true ∧ PastNormalized (normImg i) ∧
          Proves (iffF (r.1.getD i .bot) (normImg i)) := fun i => Classical.choose_spec (hNormEach i)
      have hStep1 : Proves (iffF f (r.2.subst normImg)) := by
        rw [← hSub]
        exact proves_subst_iff hLin (fun i => (hNormSpec i).2.2)
      obtain ⟨sepPat, hSep, _, hStep2⟩ := linear_separation_proves hLin normImg
      obtain ⟨g, hNormG, hStep3⟩ := separated_subst_normalize hSep
        (fun i => (hNormSpec i).1) (fun i => (hNormSpec i).2.1)
      exact ⟨g, hNormG, iff_trans hStep1 (iff_trans hStep2 hStep3)⟩
  exact hByDepth (canDepth f) f (Nat.le_refl _)

end Normalization

/-! ### 2. Section 12.2: Recording Propositions `r_τ`, Flattening `γ^♭`, and Guard Formulas `I, Δ` -/

section Flattening
variable {n : Nat}
local notation "F" => Formula n

/-- Maximum atom index occurring in a formula (plus 0 if none). -/
def maxAtom : F → Nat
  | .atom p => p
  | .bot => 0
  | .neg a => maxAtom a
  | .conj a b => max (maxAtom a) (maxAtom b)
  | .nextTime a => maxAtom a
  | .untilF a b => max (maxAtom a) (maxAtom b)
  | .previous a => maxAtom a
  | .since a b => max (maxAtom a) (maxAtom b)
  | .can _ a => maxAtom a

/-- Collect all past-state tests (`allPaths (previous x)` / `allPaths (since x y)`) in a formula. -/
def collectPastTests : F → List F
  | .atom _ => []
  | .bot => []
  | .neg a => collectPastTests a
  | .conj a b => collectPastTests a ++ collectPastTests b
  | .nextTime a => collectPastTests a
  | .untilF a b => collectPastTests a ++ collectPastTests b
  | .previous a => collectPastTests a
  | .since a b => collectPastTests a ++ collectPastTests b
  | .can C (.previous x) =>
    if C = 0 then allPaths (.previous x) :: collectPastTests x else collectPastTests x
  | .can C (.since x y) =>
    if C = 0 then allPaths (.since x y) :: (collectPastTests x ++ collectPastTests y)
    else collectPastTests x ++ collectPastTests y
  | .can _ a => collectPastTests a

/-- Well-formedness of a list `tests` of past-state tests relative to `baseAtom`. -/
def ValidTests (baseAtom : Nat) (tests : List F) : Prop :=
  tests.Nodup ∧
  ∀ τ ∈ tests,
    (∃ a, τ = allPaths (.previous a) ∧ Formula.isState a = true ∧ PastNormalized a ∧
      maxAtom a < baseAtom ∧ ∀ x ∈ collectPastTests a, x ∈ tests) ∨
    (∃ a b, τ = allPaths (.since a b) ∧ Formula.isState a = true ∧ Formula.isState b = true ∧
      PastNormalized a ∧ PastNormalized b ∧
      maxAtom a < baseAtom ∧ maxAtom b < baseAtom ∧
      (∀ x ∈ collectPastTests a, x ∈ tests) ∧ (∀ x ∈ collectPastTests b, x ∈ tests))

theorem collectPastTests_valid {γ : F} (hNorm : PastNormalized γ) :
    ∀ τ ∈ collectPastTests γ,
      (∃ a, τ = allPaths (.previous a) ∧ Formula.isState a = true ∧ PastNormalized a ∧
        maxAtom a ≤ maxAtom γ ∧ ∀ x ∈ collectPastTests a, x ∈ collectPastTests γ) ∨
      (∃ a b, τ = allPaths (.since a b) ∧ Formula.isState a = true ∧ Formula.isState b = true ∧
        PastNormalized a ∧ PastNormalized b ∧
        maxAtom a ≤ maxAtom γ ∧ maxAtom b ≤ maxAtom γ ∧
        (∀ x ∈ collectPastTests a, x ∈ collectPastTests γ) ∧
        (∀ x ∈ collectPastTests b, x ∈ collectPastTests γ)) := by
  induction hNorm with
  | atom _ | bot => intro _ h; cases h
  | neg _ ih | nextTime _ ih => exact ih
  | conj _ _ ia ib | untilF _ _ ia ib =>
    intro τ hτ
    rcases List.mem_append.mp hτ with h1 | h2
    · rcases ia τ h1 with ⟨a, rfl, hS, hN, hM, hSub⟩ | ⟨a, b, rfl, hS1, hS2, hN1, hN2, hM1, hM2, hSub1, hSub2⟩
      · exact Or.inl ⟨a, rfl, hS, hN, by simp [maxAtom]; omega, fun x hx => List.mem_append_left _ (hSub x hx)⟩
      · exact Or.inr ⟨a, b, rfl, hS1, hS2, hN1, hN2, by simp [maxAtom]; omega, by simp [maxAtom]; omega,
          fun x hx => List.mem_append_left _ (hSub1 x hx), fun x hx => List.mem_append_left _ (hSub2 x hx)⟩
    · rcases ib τ h2 with ⟨a, rfl, hS, hN, hM, hSub⟩ | ⟨a, b, rfl, hS1, hS2, hN1, hN2, hM1, hM2, hSub1, hSub2⟩
      · exact Or.inl ⟨a, rfl, hS, hN, by simp [maxAtom]; omega, fun x hx => List.mem_append_right _ (hSub x hx)⟩
      · exact Or.inr ⟨a, b, rfl, hS1, hS2, hN1, hN2, by simp [maxAtom]; omega, by simp [maxAtom]; omega,
          fun x hx => List.mem_append_right _ (hSub1 x hx), fun x hx => List.mem_append_right _ (hSub2 x hx)⟩
  | @can C a hna ih =>
    intro τ hτ
    have hEq : collectPastTests (.can C a) = collectPastTests a := by
      cases a with
      | previous x => exact (not_pastNormalized_previous x hna).elim
      | since x y => exact (not_pastNormalized_since x y hna).elim
      | atom _ | bot | neg _ | conj _ _ | nextTime _ | untilF _ _ | can _ _ => rfl
    rw [hEq] at hτ ⊢
    exact ih τ hτ
  | @stateY a hSa hna ih =>
    intro τ hτ
    have hEq : collectPastTests (allPaths (.previous a)) = allPaths (.previous a) :: collectPastTests a := by
      simp [allPaths, collectPastTests]
    rw [hEq] at hτ ⊢
    rcases List.mem_cons.mp hτ with rfl | hIn
    · exact Or.inl ⟨a, rfl, hSa, hna, by simp [allPaths, maxAtom], fun x hx => List.mem_cons_of_mem _ hx⟩
    · rcases ih τ hIn with ⟨x, rfl, hS, hN, hM, hSub⟩ | ⟨x, y, rfl, hS1, hS2, hN1, hN2, hM1, hM2, hSub1, hSub2⟩
      · exact Or.inl ⟨x, rfl, hS, hN, by simpa [allPaths, maxAtom] using hM, fun z hz => List.mem_cons_of_mem _ (hSub z hz)⟩
      · exact Or.inr ⟨x, y, rfl, hS1, hS2, hN1, hN2, by simpa [allPaths, maxAtom] using hM1,
          by simpa [allPaths, maxAtom] using hM2,
          fun z hz => List.mem_cons_of_mem _ (hSub1 z hz),
          fun z hz => List.mem_cons_of_mem _ (hSub2 z hz)⟩
  | @stateS a b hSa hSb hna hnb iha ihb =>
    intro τ hτ
    have hEq : collectPastTests (allPaths (.since a b)) =
        allPaths (.since a b) :: (collectPastTests a ++ collectPastTests b) := by
      simp [allPaths, collectPastTests]
    rw [hEq] at hτ ⊢
    rcases List.mem_cons.mp hτ with rfl | hIn
    · exact Or.inr ⟨a, b, rfl, hSa, hSb, hna, hnb, by simp [allPaths, maxAtom]; omega, by simp [allPaths, maxAtom]; omega,
        fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx),
        fun x hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx)⟩
    · rcases List.mem_append.mp hIn with h1 | h2
      · rcases iha τ h1 with ⟨x, rfl, hS, hN, hM, hSub⟩ | ⟨x, y, rfl, hS1, hS2, hN1, hN2, hM1, hM2, hSub1, hSub2⟩
        · exact Or.inl ⟨x, rfl, hS, hN, by simp [allPaths, maxAtom]; omega,
            fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ (hSub z hz))⟩
        · exact Or.inr ⟨x, y, rfl, hS1, hS2, hN1, hN2, by simp [allPaths, maxAtom]; omega,
            by simp [allPaths, maxAtom]; omega,
            fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ (hSub1 z hz)),
            fun z hz => List.mem_cons_of_mem _ (List.mem_append_left _ (hSub2 z hz))⟩
      · rcases ihb τ h2 with ⟨x, rfl, hS, hN, hM, hSub⟩ | ⟨x, y, rfl, hS1, hS2, hN1, hN2, hM1, hM2, hSub1, hSub2⟩
        · exact Or.inl ⟨x, rfl, hS, hN, by simp [allPaths, maxAtom]; omega,
            fun z hz => List.mem_cons_of_mem _ (List.mem_append_right _ (hSub z hz))⟩
        · exact Or.inr ⟨x, y, rfl, hS1, hS2, hN1, hN2, by simp [allPaths, maxAtom]; omega,
            by simp [allPaths, maxAtom]; omega,
            fun z hz => List.mem_cons_of_mem _ (List.mem_append_right _ (hSub1 z hz)),
            fun z hz => List.mem_cons_of_mem _ (List.mem_append_right _ (hSub2 z hz))⟩

theorem validTests_of_pastNormalized {γ : F} (hNorm : PastNormalized γ) :
    ValidTests (maxAtom γ + 1) (dedup (collectPastTests γ)) := by
  refine ⟨nodup_dedup _, fun τ hτ => ?_⟩
  rcases collectPastTests_valid hNorm τ (mem_dedup.mp hτ) with
    ⟨a, rfl, hS, hN, hM, hSub⟩ | ⟨a, b, rfl, hS1, hS2, hN1, hN2, hM1, hM2, hSub1, hSub2⟩
  · exact Or.inl ⟨a, rfl, hS, hN, by omega, fun x hx => mem_dedup.mpr (hSub x hx)⟩
  · exact Or.inr ⟨a, b, rfl, hS1, hS2, hN1, hN2, by omega, by omega,
      fun x hx => mem_dedup.mpr (hSub1 x hx), fun x hx => mem_dedup.mpr (hSub2 x hx)⟩

/-- Flatten a formula by replacing every test `τ ∈ tests` (of the form `can C a`) with its
    recording atom `baseAtom + idx(τ)`. -/
def flatten (baseAtom : Nat) (tests : List F) : F → F
  | .atom p => .atom p
  | .bot => .bot
  | .neg a => .neg (flatten baseAtom tests a)
  | .conj a b => .conj (flatten baseAtom tests a) (flatten baseAtom tests b)
  | .nextTime a => .nextTime (flatten baseAtom tests a)
  | .untilF a b => .untilF (flatten baseAtom tests a) (flatten baseAtom tests b)
  | .previous a => .previous (flatten baseAtom tests a)
  | .since a b => .since (flatten baseAtom tests a) (flatten baseAtom tests b)
  | .can C a =>
    if h : (.can C a : F) ∈ tests then .atom (baseAtom + (listIdxOf tests (.can C a) h).val)
    else .can C (flatten baseAtom tests a)

theorem not_mem_validTests_can {baseAtom : Nat} {tests : List F}
    (hVT : ValidTests baseAtom tests) (C : Coalition n) {a : F} (ha : PastNormalized a) :
    (.can C a : F) ∉ tests := by
  intro h
  rcases hVT.2 _ h with ⟨x, hEq, _⟩ | ⟨x, y, hEq, _⟩
  · simp only [allPaths] at hEq; injection hEq with _ hA; subst hA; exact not_pastNormalized_previous x ha
  · simp only [allPaths] at hEq; injection hEq with _ hA; subst hA; exact not_pastNormalized_since x y ha

theorem flatten_hasPast_false {baseAtom : Nat} {tests : List F} (hVT : ValidTests baseAtom tests)
    {ψ : F} (hNorm : PastNormalized ψ) (hSub : ∀ τ ∈ collectPastTests ψ, τ ∈ tests) :
    (flatten baseAtom tests ψ).hasPast = false := by
  induction hNorm with
  | atom _ | bot => rfl
  | neg _ ih | nextTime _ ih => exact ih hSub
  | conj _ _ ia ib | untilF _ _ ia ib =>
    simp only [flatten, Expr.hasPast, Bool.or_eq_false_iff]
    exact ⟨ia fun τ h => hSub τ (List.mem_append_left _ h), ib fun τ h => hSub τ (List.mem_append_right _ h)⟩
  | @can C a hna ih =>
    simp only [flatten, not_mem_validTests_can hVT C hna, ↓reduceDIte, Expr.hasPast]
    apply ih
    intro τ hτ; apply hSub τ
    cases a with
    | previous x => exact (not_pastNormalized_previous x hna).elim
    | since x y => exact (not_pastNormalized_since x y hna).elim
    | atom _ | bot | neg _ | conj _ _ | nextTime _ | untilF _ _ | can _ _ => exact hτ
  | @stateY a _ _ _ =>
    have hMem : (.can 0 (.previous a) : F) ∈ tests := hSub _ (by simp [allPaths, collectPastTests])
    simp only [allPaths, flatten, hMem, ↓reduceDIte, Expr.hasPast]
  | @stateS a b _ _ _ _ _ _ =>
    have hMem : (.can 0 (.since a b) : F) ∈ tests := hSub _ (by simp [allPaths, collectPastTests])
    simp only [allPaths, flatten, hMem, ↓reduceDIte, Expr.hasPast]

theorem flatten_isState {baseAtom : Nat} {tests : List F}
    {ψ : F} (hState : Formula.isState ψ = true) :
    Formula.isState (flatten baseAtom tests ψ) = true := by
  induction ψ with
  | atom _ | bot => rfl
  | neg _ ih => exact ih hState
  | conj a b ia ib =>
    simp only [flatten, Formula.isState, Expr.isState, Bool.and_eq_true] at hState ⊢
    exact ⟨ia hState.1, ib hState.2⟩
  | can C a _ => simp only [flatten]; split <;> rfl
  | nextTime _ | untilF _ _ | previous _ | since _ _ =>
    simp [Formula.isState, Expr.isState] at hState

/-- Substitution mapping each recording atom `r_τ` back to the state formula `τ`, leaving original atoms fixed. -/
def restoreSubst (baseAtom : Nat) (tests : List F) (hVT : ValidTests baseAtom tests) :
    Nat → Formula.State n := fun i =>
  if h : baseAtom ≤ i ∧ i - baseAtom < tests.length then
    let τ := tests[i - baseAtom]'h.2
    have hτS : Formula.isState τ = true := by
      rcases hVT.2 τ (List.getElem_mem h.2) with ⟨_, hEq, _⟩ | ⟨_, _, hEq, _⟩ <;> simp [hEq, allPaths, Formula.isState, Expr.isState]
    ⟨τ, hτS⟩
  else ⟨.atom i, rfl⟩

theorem subst_restore_flatten {baseAtom : Nat} {tests : List F} (hVT : ValidTests baseAtom tests)
    {ψ : F} (hNorm : PastNormalized ψ) (hMax : maxAtom ψ < baseAtom)
    (hSub : ∀ τ ∈ collectPastTests ψ, τ ∈ tests) :
    (flatten baseAtom tests ψ).subst (fun i => (restoreSubst baseAtom tests hVT i).val) = ψ := by
  induction hNorm with
  | atom p =>
    simp only [flatten, Expr.subst, restoreSubst]
    have hNotGe : ¬ (baseAtom ≤ p ∧ p - baseAtom < tests.length) := by simp [maxAtom] at hMax; omega
    simp [hNotGe]
  | bot => rfl
  | neg _ ih => exact congrArg Expr.neg (ih hMax hSub)
  | conj _ _ ia ib =>
    simp only [flatten, Expr.subst]
    simp only [maxAtom] at hMax
    rw [ia (by omega) (fun τ h => hSub τ (List.mem_append_left _ h)),
        ib (by omega) (fun τ h => hSub τ (List.mem_append_right _ h))]
  | nextTime _ ih => exact congrArg Expr.nextTime (ih hMax hSub)
  | untilF _ _ ia ib =>
    simp only [flatten, Expr.subst]
    simp only [maxAtom] at hMax
    rw [ia (by omega) (fun τ h => hSub τ (List.mem_append_left _ h)),
        ib (by omega) (fun τ h => hSub τ (List.mem_append_right _ h))]
  | @can C a hna ih =>
    simp only [flatten, not_mem_validTests_can hVT C hna, ↓reduceDIte, Expr.subst]
    apply congrArg (Expr.can C)
    apply ih hMax
    intro τ hτ; apply hSub τ
    cases a with
    | previous x => exact (not_pastNormalized_previous x hna).elim
    | since x y => exact (not_pastNormalized_since x y hna).elim
    | atom _ | bot | neg _ | conj _ _ | nextTime _ | untilF _ _ | can _ _ => exact hτ
  | @stateY a _ _ _ =>
    have hMem : (.can 0 (.previous a) : F) ∈ tests := hSub _ (by simp [allPaths, collectPastTests])
    simp only [allPaths, flatten, hMem, ↓reduceDIte, Expr.subst, restoreSubst]
    let idx := listIdxOf tests (.can 0 (.previous a)) hMem
    have hCond : baseAtom ≤ baseAtom + idx.val ∧ baseAtom + idx.val - baseAtom < tests.length :=
      ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact idx.isLt⟩
    split
    · simp only [Nat.add_sub_cancel_left]; exact listIdxOf_getElem tests _ hMem
    · rename_i hNo; exact (hNo hCond).elim
  | @stateS a b _ _ _ _ _ _ =>
    have hMem : (.can 0 (.since a b) : F) ∈ tests := hSub _ (by simp [allPaths, collectPastTests])
    simp only [allPaths, flatten, hMem, ↓reduceDIte, Expr.subst, restoreSubst]
    let idx := listIdxOf tests (.can 0 (.since a b)) hMem
    have hCond : baseAtom ≤ baseAtom + idx.val ∧ baseAtom + idx.val - baseAtom < tests.length :=
      ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact idx.isLt⟩
    split
    · simp only [Nat.add_sub_cancel_left]; exact listIdxOf_getElem tests _ hMem
    · rename_i hNo; exact (hNo hCond).elim

/-- Table 1 initial condition for a test `τ ∈ tests`. -/
def initOfTest (baseAtom : Nat) (tests : List F) (τ : F) : F :=
  if h : τ ∈ tests then
    let r : F := .atom (baseAtom + (listIdxOf tests τ h).val)
    match τ with
    | .can _ (.previous _) => neg r
    | .can _ (.since _ b) => iffF r (flatten baseAtom tests b)
    | _ => top
  else top

/-- Table 1 one-step update condition for a test `τ ∈ tests`. -/
def stepOfTest (baseAtom : Nat) (tests : List F) (τ : F) : F :=
  if h : τ ∈ tests then
    let r : F := .atom (baseAtom + (listIdxOf tests τ h).val)
    match τ with
    | .can _ (.previous a) => iffF (nextTime r) (flatten baseAtom tests a)
    | .can _ (.since a b) =>
      iffF (nextTime r) (disj (nextTime (flatten baseAtom tests b))
        (conj (nextTime (flatten baseAtom tests a)) r))
    | _ => top
  else top

def initGuard (baseAtom : Nat) (tests : List F) : F :=
  andList (tests.map (initOfTest baseAtom tests))

def stepGuard (baseAtom : Nat) (tests : List F) : F :=
  andList (tests.map (stepOfTest baseAtom tests))

theorem andList_hasPast_false : ∀ {fs : List F},
    (∀ f ∈ fs, f.hasPast = false) → (andList fs).hasPast = false
  | [], _ => rfl
  | f :: fs, h => by
    simp only [andList, Expr.hasPast, Bool.or_eq_false_iff]
    exact ⟨h f List.mem_cons_self, andList_hasPast_false fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem initGuard_hasPast_false {baseAtom : Nat} {tests : List F} (hVT : ValidTests baseAtom tests) :
    (initGuard baseAtom tests).hasPast = false := by
  apply andList_hasPast_false
  intro f hf
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
  unfold initOfTest
  simp only [hτ, ↓reduceDIte]
  rcases hVT.2 τ hτ with ⟨a, rfl, _, _, _, _⟩ | ⟨a, b, rfl, _, _, _, hNb, _, _, _, hSubB⟩
  · rfl
  · have hFb := flatten_hasPast_false hVT hNb hSubB
    simp [allPaths, iffF, imp, Expr.hasPast, hFb]

theorem stepGuard_hasPast_false {baseAtom : Nat} {tests : List F} (hVT : ValidTests baseAtom tests) :
    (stepGuard baseAtom tests).hasPast = false := by
  apply andList_hasPast_false
  intro f hf
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
  unfold stepOfTest
  simp only [hτ, ↓reduceDIte]
  rcases hVT.2 τ hτ with ⟨a, rfl, _, hNa, _, hSubA⟩ | ⟨a, b, rfl, _, _, hNa, hNb, _, _, hSubA, hSubB⟩
  · have hFa := flatten_hasPast_false hVT hNa hSubA
    simp [allPaths, iffF, imp, Expr.hasPast, hFa]
  · have hFa := flatten_hasPast_false hVT hNa hSubA
    have hFb := flatten_hasPast_false hVT hNb hSubB
    simp [allPaths, iffF, imp, disj, Expr.hasPast, hFa, hFb]

theorem initGuard_isState {baseAtom : Nat} {tests : List F} (hVT : ValidTests baseAtom tests) :
    Formula.isState (initGuard baseAtom tests) = true := by
  have hAnd : ∀ {fs : List F}, (∀ f ∈ fs, Formula.isState f = true) → Formula.isState (andList fs) = true := by
    intro fs; induction fs with
    | nil => intro _; rfl
    | cons f rest ih =>
      intro h; simp only [andList, Formula.isState, Expr.isState, Bool.and_eq_true]
      exact ⟨h f List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  apply hAnd
  intro f hf
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hf
  unfold initOfTest
  simp only [hτ, ↓reduceDIte]
  rcases hVT.2 τ hτ with ⟨a, rfl, _, _, _, _⟩ | ⟨a, b, rfl, _, hSb, _, _, _, _, _, _⟩
  · rfl
  · have hS := flatten_isState (baseAtom := baseAtom) (tests := tests) hSb
    simp only [allPaths, iffF, imp, Formula.isState, Expr.isState] at hS ⊢
    simp [hS]

/-! ### 3. Lemma 12.1: Validity Reduction (`guard_valid`) -/

private theorem holds_allPaths_iff (game : Game.{u} n) (a : F) (w : game.Path) (k : Nat) :
    game.Holds (allPaths a) w k ↔ ∀ v : game.Path, game.SameHistory v w k → game.Holds a v k := by
  constructor
  · rintro ⟨σ, hσ⟩ v hSame
    apply hσ v
    refine ⟨hSame, fun t _ => ?_⟩
    obtain ⟨move, hMove⟩ := v.property t
    exact ⟨move, fun i hi => by simp at hi, hMove⟩
  · intro hAll
    exact ⟨game.defaultStrategy, fun v hOut => hAll v hOut.1⟩

private theorem holds_stateY_iff (game : Game.{u} n) {a : F} (ha : Formula.isState a = true)
    (v : game.Path) (k : Nat) :
    game.Holds (allPaths (.previous a)) v k ↔ 0 < k ∧ game.Holds a v (k - 1) := by
  rw [holds_allPaths_iff]
  constructor
  · intro h
    exact h v (Game.SameHistory.refl game v k)
  · rintro ⟨hk, haPrev⟩ u hSame
    refine ⟨hk, ?_⟩
    exact (Game.state_history_invariant game game.stateValuation a ha
      (Game.SameHistory.mono game hSame (by omega))).mpr haPrev

private theorem holds_stateS_iff (game : Game.{u} n) {a b : F}
    (ha : Formula.isState a = true) (hb : Formula.isState b = true) (v : game.Path) (k : Nat) :
    game.Holds (allPaths (.since a b)) v k ↔
      ∃ t ≤ k, game.Holds b v t ∧ ∀ j, t < j → j ≤ k → game.Holds a v j := by
  rw [holds_allPaths_iff]
  constructor
  · intro h
    exact h v (Game.SameHistory.refl game v k)
  · rintro ⟨t, htk, hbt, haj⟩ u hSame
    refine ⟨t, htk, ?_, fun j htj hjk => ?_⟩
    · exact (Game.state_history_invariant game game.stateValuation b hb
        (Game.SameHistory.mono game hSame htk)).mpr hbt
    · exact (Game.state_history_invariant game game.stateValuation a ha
        (Game.SameHistory.mono game hSame hjk)).mpr (haj j htj hjk)

/-- **Lemma 12.1** (`guard_valid`): if `γ` is `PastNormalized` and valid in history-preserving
    semantics, then `(I ∧ AG Δ) → AG γ^♭` is a valid original-language formula (at position `0`). -/
theorem guard_valid {γ : F} (hNorm : PastNormalized γ) (hValid : Valid.{u} γ) :
    let baseAtom := maxAtom γ + 1
    let tests := dedup (collectPastTests γ)
    ∀ (game : Game.{u} n) (word0 : game.Path),
      game.Holds (imp (conj (initGuard baseAtom tests) (allPaths (always (stepGuard baseAtom tests))))
        (allPaths (always (flatten baseAtom tests γ)))) word0 0 := by
  intro baseAtom tests game word0
  have hVT : ValidTests baseAtom tests := validTests_of_pastNormalized hNorm
  apply Game.holds_imp.mpr
  rintro ⟨hInit0, hAGStep0⟩
  have hInitV : ∀ v : game.Path, v.val 0 = word0.val 0 →
      game.Holds (initGuard baseAtom tests) v 0 := by
    intro v hv0
    have hSame0 : game.SameHistory v word0 0 := fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact hv0
    exact (Game.state_history_invariant game game.stateValuation _ (initGuard_isState hVT) hSame0).mpr hInit0
  have hStepV : ∀ v : game.Path, v.val 0 = word0.val 0 → ∀ k : Nat,
      game.Holds (stepGuard baseAtom tests) v k := by
    intro v hv0 k
    have hSame0 : game.SameHistory v word0 0 := fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact hv0
    have hG := (holds_allPaths_iff game _ word0 0).mp hAGStep0 v hSame0
    exact (Game.holds_always.mp hG) k (Nat.zero_le k)
  have hAgree : ∀ sz : Nat, ∀ ψ : F, exprSize ψ ≤ sz →
      PastNormalized ψ → (∀ τ ∈ collectPastTests ψ, τ ∈ tests) →
      ∀ (v : game.Path), v.val 0 = word0.val 0 → ∀ k : Nat,
        game.Holds (flatten baseAtom tests ψ) v k ↔ game.Holds ψ v k := by
    intro sz
    induction sz using Nat.strongRecOn with
    | ind sz ih =>
      intro ψ hSz hN hSub v hv0 k
      cases hN with
      | atom _ | bot => exact Iff.rfl
      | @neg a hna =>
        exact not_congr (ih (exprSize a) (by simp [exprSize] at hSz; omega) a (Nat.le_refl _) hna hSub v hv0 k)
      | @conj a b hna hnb =>
        exact and_congr
          (ih (exprSize a) (by simp [exprSize] at hSz; omega) a (Nat.le_refl _) hna
            (fun τ h => hSub τ (List.mem_append_left _ h)) v hv0 k)
          (ih (exprSize b) (by simp [exprSize] at hSz; omega) b (Nat.le_refl _) hnb
            (fun τ h => hSub τ (List.mem_append_right _ h)) v hv0 k)
      | @nextTime a hna =>
        exact ih (exprSize a) (by simp [exprSize] at hSz; omega) a (Nat.le_refl _) hna hSub v hv0 (k + 1)
      | @untilF a b hna hnb =>
        apply exists_congr; intro t
        apply and_congr Iff.rfl
        apply and_congr
        · exact ih (exprSize b) (by simp [exprSize] at hSz; omega) b (Nat.le_refl _) hnb
            (fun τ h => hSub τ (List.mem_append_right _ h)) v hv0 t
        · apply forall_congr'; intro j
          apply imp_congr_right; intro _
          apply imp_congr_right; intro _
          exact ih (exprSize a) (by simp [exprSize] at hSz; omega) a (Nat.le_refl _) hna
            (fun τ h => hSub τ (List.mem_append_left _ h)) v hv0 j
      | @can C a hna =>
        simp only [flatten, not_mem_validTests_can hVT C hna, ↓reduceDIte]
        have hSubA : ∀ τ ∈ collectPastTests a, τ ∈ tests := by
          intro τ hτ; apply hSub τ
          cases a with
          | previous x => exact (not_pastNormalized_previous x hna).elim
          | since x y => exact (not_pastNormalized_since x y hna).elim
          | atom _ | bot | neg _ | conj _ _ | nextTime _ | untilF _ _ | can _ _ => exact hτ
        apply exists_congr; intro σ
        apply forall_congr'; intro u
        apply imp_congr_right; intro hOut
        have hu0 : u.val 0 = word0.val 0 := (hOut.1 0 (Nat.zero_le k)).trans hv0
        exact ih (exprSize a) (by simp [exprSize] at hSz; omega) a (Nat.le_refl _) hna hSubA u hu0 k
      | @stateY a hSa hna =>
        have hMem : (.can 0 (.previous a) : F) ∈ tests := hSub _ (by simp [allPaths, collectPastTests])
        have hSubA : ∀ τ ∈ collectPastTests a, τ ∈ tests := fun τ h =>
          hSub τ (by simp [allPaths, collectPastTests, h])
        have hIHa : ∀ t, game.Holds (flatten baseAtom tests a) v t ↔ game.Holds a v t := fun t =>
          ih (exprSize a) (by simp [allPaths, exprSize] at hSz; omega) a (Nat.le_refl _) hna hSubA v hv0 t
        have hFlatY : flatten baseAtom tests (allPaths (.previous a)) =
            .atom (baseAtom + (listIdxOf tests (.can 0 (.previous a)) hMem).val) := by
          simp only [allPaths, flatten, hMem, ↓reduceDIte]
        rw [hFlatY, holds_stateY_iff game hSa v k]
        cases k with
        | zero =>
          have hInitAll := (holds_andList game _ v 0).mp (hInitV v hv0)
          have hInitτ := hInitAll _ (List.mem_map.mpr ⟨.can 0 (.previous a), hMem, rfl⟩)
          simp only [initOfTest, hMem, ↓reduceDIte] at hInitτ
          simp only [Nat.lt_irrefl, false_and, iff_false]
          exact hInitτ
        | succ k' =>
          have hStepAll := (holds_andList game _ v k').mp (hStepV v hv0 k')
          have hStepτ := hStepAll _ (List.mem_map.mpr ⟨.can 0 (.previous a), hMem, rfl⟩)
          simp only [stepOfTest, hMem, ↓reduceDIte] at hStepτ
          have hIff := Game.holds_iff.mp hStepτ
          simp only [Nat.zero_lt_succ, Nat.add_sub_cancel, true_and]
          exact hIff.trans (hIHa k')
      | @stateS a b hSa hSb hna hnb =>
        have hMem : (.can 0 (.since a b) : F) ∈ tests := hSub _ (by simp [allPaths, collectPastTests])
        have hSubA : ∀ τ ∈ collectPastTests a, τ ∈ tests := fun τ h =>
          hSub τ (by simp [allPaths, collectPastTests, h])
        have hSubB : ∀ τ ∈ collectPastTests b, τ ∈ tests := fun τ h =>
          hSub τ (by simp [allPaths, collectPastTests, h])
        have hIHa : ∀ t, game.Holds (flatten baseAtom tests a) v t ↔ game.Holds a v t := fun t =>
          ih (exprSize a) (by simp [allPaths, exprSize] at hSz; omega) a (Nat.le_refl _) hna hSubA v hv0 t
        have hIHb : ∀ t, game.Holds (flatten baseAtom tests b) v t ↔ game.Holds b v t := fun t =>
          ih (exprSize b) (by simp [allPaths, exprSize] at hSz; omega) b (Nat.le_refl _) hnb hSubB v hv0 t
        have hFlatS : flatten baseAtom tests (allPaths (.since a b)) =
            .atom (baseAtom + (listIdxOf tests (.can 0 (.since a b)) hMem).val) := by
          simp only [allPaths, flatten, hMem, ↓reduceDIte]
        rw [hFlatS, holds_stateS_iff game hSa hSb v k]
        induction k with
        | zero =>
          have hInitAll := (holds_andList game _ v 0).mp (hInitV v hv0)
          have hInitτ := hInitAll _ (List.mem_map.mpr ⟨.can 0 (.since a b), hMem, rfl⟩)
          simp only [initOfTest, hMem, ↓reduceDIte] at hInitτ
          have hIff := (Game.holds_iff.mp hInitτ).trans (hIHb 0)
          apply hIff.trans
          constructor
          · intro hb0; exact ⟨0, Nat.le_refl 0, hb0, fun j h1 h2 => by omega⟩
          · rintro ⟨t, ht, hbt, _⟩
            have ht0 : t = 0 := by omega
            subst ht0; exact hbt
        | succ k' ihk =>
          have hStepAll := (holds_andList game _ v k').mp (hStepV v hv0 k')
          have hStepτ := hStepAll _ (List.mem_map.mpr ⟨.can 0 (.since a b), hMem, rfl⟩)
          simp only [stepOfTest, hMem, ↓reduceDIte] at hStepτ
          have hIff := Game.holds_iff.mp hStepτ
          have hDisj : game.Holds (disj (nextTime (flatten baseAtom tests b))
              (conj (nextTime (flatten baseAtom tests a)) (.atom (baseAtom + (listIdxOf tests (.can 0 (.since a b)) hMem).val)))) v k' ↔
              game.Holds b v (k' + 1) ∨ (game.Holds a v (k' + 1) ∧
                ∃ t ≤ k', game.Holds b v t ∧ ∀ j, t < j → j ≤ k' → game.Holds a v j) :=
            Game.holds_disj.trans (or_congr (hIHb (k' + 1)) (and_congr (hIHa (k' + 1)) ihk))
          apply (hIff.trans hDisj).trans
          constructor
          · rintro (hb1 | ⟨ha1, t, htk, hbt, haj⟩)
            · exact ⟨k' + 1, Nat.le_refl _, hb1, fun j h1 h2 => by omega⟩
            · refine ⟨t, by omega, hbt, fun j htj hjk => ?_⟩
              by_cases hEq : j = k' + 1
              · exact hEq ▸ ha1
              · exact haj j htj (by omega)
          · rintro ⟨t, htk, hbt, haj⟩
            by_cases hEq : t = k' + 1
            · exact Or.inl (hEq ▸ hbt)
            · exact Or.inr ⟨haj (k' + 1) (by omega) (Nat.le_refl _),
                t, by omega, hbt, fun j htj hjk => haj j htj (by omega)⟩
  -- Now conclude `game.Holds (allPaths (always (flatten baseAtom tests γ))) word0 0`!
  apply (holds_allPaths_iff game _ word0 0).mpr
  intro v hSame0
  apply Game.holds_always.mpr
  intro k _
  have hv0 : v.val 0 = word0.val 0 := hSame0 0 (Nat.le_refl 0)
  exact (hAgree (exprSize γ) γ (Nat.le_refl _) hNorm (fun τ h => mem_dedup.mpr h) v hv0 k).mpr
    (hValid game v k)

end Flattening

/-! ### 4. Theorem 12.2 (Full Past Completeness) & Main Theorem 1.1 -/

section MainTheorems
variable {n : Nat}
local notation "F" => Formula n

private theorem proves_andList : ∀ {fs : List F}, (∀ f ∈ fs, Proves f) → Proves (andList fs)
  | [], _ => tautology _ (by simp [andList])
  | f :: fs, h =>
    fromTwo (h f List.mem_cons_self) (proves_andList fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun _ h1 h2 => ⟨h1, h2⟩)

private theorem proves_imp_andList {p : F} : ∀ {fs : List F},
    (∀ f ∈ fs, Proves (imp p f)) → Proves (imp p (andList fs))
  | [], _ => tautology _ (by simp [andList])
  | f :: fs, h =>
    fromTwo (h f List.mem_cons_self) (proves_imp_andList fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun _ h1 h2 => (eval_imp ..).mpr fun hp => ⟨(eval_imp ..).mp h1 hp, (eval_imp ..).mp h2 hp⟩)

/-- **Theorem 12.2** (`weak_completeness`): unconditional weak completeness of `\sys`
    on the full `ATL*_lp` language under history-preserving semantics. -/
theorem weak_completeness : Calculus.WeakCompleteness.{u} n := by
  intro f hValidF
  -- 1. Normalize `f` into `γ` (`PastNormalized γ`, `Proves (iffF f γ)`)!
  obtain ⟨γ, hNorm, hEqFG⟩ := normalize_formula f
  have hValidG : Valid.{u} γ := fun game word k =>
    (Game.holds_iff.mp (Calculus.soundness.{u} hEqFG game word k)).mp (hValidF game word k)
  -- 2. Build recording propositions `baseAtom`, `tests`, `I`, `Δ`, `γ^♭`!
  let baseAtom := maxAtom γ + 1
  let tests := dedup (collectPastTests γ)
  have hVT : ValidTests baseAtom tests := validTests_of_pastNormalized hNorm
  let I := initGuard baseAtom tests
  let Δ := stepGuard baseAtom tests
  let γFlat := flatten baseAtom tests γ
  let thmOrig : F := imp (conj I (allPaths (always Δ))) (allPaths (always γFlat))
  have hNoPast : thmOrig.hasPast = false := by
    have hI := initGuard_hasPast_false hVT
    have hD := stepGuard_hasPast_false hVT
    have hG := flatten_hasPast_false hVT hNorm (fun τ h => mem_dedup.mpr h)
    simp [thmOrig, I, Δ, γFlat, imp, allPaths, always, eventually, top, Expr.hasPast, hI, hD, hG]
  -- 3. By Lemma 12.1 (`guard_valid`) + Theorem 1.1(2) (`original_weak_completeness_standard`),
  --    prove `thmOrig` in `\sys`!
  have hProvOrig : Proves thmOrig :=
    original_weak_completeness_standard.{u} thmOrig hNoPast (guard_valid.{u} hNorm hValidG)
  -- 4. Substitute `r_τ ↦ τ` using `Derivable.uniformSubstitution`!
  let σ : Nat → Formula.State n := restoreSubst baseAtom tests hVT
  let σVal : Nat → F := fun i => (σ i).val
  have hProvSubst : Proves (thmOrig.subst σVal) := Derivable.uniformSubstitution thmOrig σ hProvOrig
  have hGammaBack : γFlat.subst σVal = γ :=
    subst_restore_flatten hVT hNorm (Nat.lt_succ_self _) (fun τ h => mem_dedup.mpr h)
  -- Helper: restoring `r_τ` gives `τ`!
  have hRestoreIdx : ∀ (τ : F) (h : τ ∈ tests),
      σVal (baseAtom + (listIdxOf tests τ h).val) = τ := by
    intro τ h
    let idx := listIdxOf tests τ h
    have hCond : baseAtom ≤ baseAtom + idx.val ∧ baseAtom + idx.val - baseAtom < tests.length :=
      ⟨Nat.le_add_right _ _, by rw [Nat.add_sub_cancel_left]; exact idx.isLt⟩
    simp only [σVal, σ, restoreSubst]
    split
    · simp only [Nat.add_sub_cancel_left]; exact listIdxOf_getElem tests τ h
    · rename_i hNo; exact (hNo hCond).elim
  -- 5. Discharge `¬b → I[r_τ ↦ τ]` via `past_init` (Equation 5.1)!
  have hDischInit : Proves (imp (neg (previous top)) (I.subst σVal)) := by
    unfold I initGuard
    rw [subst_andList, List.map_map]
    apply proves_imp_andList
    intro g hg
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hg
    simp only [Function.comp_apply, initOfTest, hτ, ↓reduceDIte]
    rcases hVT.2 τ hτ with ⟨a, rfl, hSa, _, _, _⟩ | ⟨a, b, rfl, hSa, hSb, _, hNb, _, hMb, _, hSubB⟩
    · have hR := hRestoreIdx (allPaths (.previous a)) hτ
      change Proves (imp (neg (previous top)) (neg (σVal (baseAtom + (listIdxOf tests (allPaths (.previous a)) hτ).val))))
      rw [hR]
      have hPI := past_init ⟨a, hSa⟩ ⟨.bot, rfl⟩
      exact fromOne hPI (fun _ h => (eval_imp ..).mpr fun hnb => ((eval_conj ..).mp ((eval_imp ..).mp h hnb)).1)
    · have hR := hRestoreIdx (allPaths (.since a b)) hτ
      have hBBack : (flatten baseAtom tests b).subst σVal = b :=
        subst_restore_flatten hVT hNb hMb hSubB
      change Proves (imp (neg (previous top)) ((iffF (.atom (baseAtom + (listIdxOf tests (allPaths (.since a b)) hτ).val)) (flatten baseAtom tests b)).subst σVal))
      rw [Expr.subst_iffF]
      change Proves (imp (neg (previous top)) (iffF (σVal (baseAtom + (listIdxOf tests (allPaths (.since a b)) hτ).val)) ((flatten baseAtom tests b).subst σVal)))
      rw [hR, hBBack]
      have hPI := past_init ⟨a, hSa⟩ ⟨b, hSb⟩
      exact fromOne hPI (fun _ h => (eval_imp ..).mpr fun hnb => ((eval_conj ..).mp ((eval_imp ..).mp h hnb)).2)
  -- 6. Discharge `Δ[r_τ ↦ τ]` via `y_rec` & `s_rec` (Equations 5.2–5.3), then `necG` & `necA`!
  have hDischStep : Proves (Δ.subst σVal) := by
    unfold Δ stepGuard
    rw [subst_andList, List.map_map]
    apply proves_andList
    intro g hg
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hg
    simp only [Function.comp_apply, stepOfTest, hτ, ↓reduceDIte]
    rcases hVT.2 τ hτ with ⟨a, rfl, hSa, hNa, hMa, hSubA⟩ | ⟨a, b, rfl, hSa, hSb, hNa, hNb, hMa, hMb, hSubA, hSubB⟩
    · have hR := hRestoreIdx (allPaths (.previous a)) hτ
      have hABack : (flatten baseAtom tests a).subst σVal = a :=
        subst_restore_flatten hVT hNa hMa hSubA
      change Proves ((iffF (nextTime (.atom (baseAtom + (listIdxOf tests (allPaths (.previous a)) hτ).val))) (flatten baseAtom tests a)).subst σVal)
      rw [Expr.subst_iffF]
      change Proves (iffF (nextTime (σVal (baseAtom + (listIdxOf tests (allPaths (.previous a)) hτ).val))) ((flatten baseAtom tests a).subst σVal))
      rw [hR, hABack]
      exact y_rec ⟨a, hSa⟩
    · have hR := hRestoreIdx (allPaths (.since a b)) hτ
      have hABack : (flatten baseAtom tests a).subst σVal = a :=
        subst_restore_flatten hVT hNa hMa hSubA
      have hBBack : (flatten baseAtom tests b).subst σVal = b :=
        subst_restore_flatten hVT hNb hMb hSubB
      change Proves ((iffF (nextTime (.atom (baseAtom + (listIdxOf tests (allPaths (.since a b)) hτ).val)))
        (disj (nextTime (flatten baseAtom tests b)) (conj (nextTime (flatten baseAtom tests a)) (.atom (baseAtom + (listIdxOf tests (allPaths (.since a b)) hτ).val))))).subst σVal)
      rw [Expr.subst_iffF, Expr.subst_disj]
      change Proves (iffF (nextTime (σVal (baseAtom + (listIdxOf tests (allPaths (.since a b)) hτ).val)))
        (disj (nextTime ((flatten baseAtom tests b).subst σVal))
          (conj (nextTime ((flatten baseAtom tests a).subst σVal)) (σVal (baseAtom + (listIdxOf tests (allPaths (.since a b)) hτ).val)))))
      rw [hR, hABack, hBBack]
      exact s_rec ⟨a, hSa⟩ ⟨b, hSb⟩
  have hDischAGStep : Proves (allPaths (always (Δ.subst σVal))) := necA (necG hDischStep)
  -- 7. Combine to get `Proves (imp (neg (previous top)) (always γ))`, then Lemma 5.2 (`origin_elimination`)!
  have hSubstUnfold : thmOrig.subst σVal =
      imp (conj (I.subst σVal) (allPaths (always (Δ.subst σVal)))) (allPaths (always γ)) := by
    simp only [thmOrig, imp, allPaths, always, eventually, top, Expr.subst, hGammaBack]
  rw [hSubstUnfold] at hProvSubst
  have hOriginAG : Proves (imp (neg (previous top)) (allPaths (always γ))) := by
    apply consequence [imp (conj (I.subst σVal) (allPaths (always (Δ.subst σVal)))) (allPaths (always γ)),
      imp (neg (previous top)) (I.subst σVal), allPaths (always (Δ.subst σVal))]
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hProvSubst
      · exact hDischInit
      · exact hDischAGStep
    · intro v env
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, eval_imp, eval_conj] at env ⊢
      intro hnb
      exact env.1 ⟨env.2.1 hnb, env.2.2.1⟩
  have hOriginG : Proves (imp (neg (previous top)) (always γ)) :=
    imp_trans hOriginAG (pathCurrent (always γ))
  have hProvGamma : Proves γ := origin_elimination hOriginG
  exact fromTwo hProvGamma hEqFG (fun _ h1 h2 => ((eval_iffF ..).mp h2).mpr h1)

/-- Unconditional `Calculus.StateRealization`: every consistent `ATL*_lp` state formula is
    realized at some position `k` of some concurrent game path. -/
theorem state_realization : Calculus.StateRealization.{u} n :=
  (Calculus.realization_iff_weak_completeness.{u}).mpr weak_completeness.{u}

/-- **Main Theorem 1.1** of the paper:
    1. Soundness of `\sys` on the full `ATL*_lp` language under history-preserving semantics.
    2. Unconditional weak completeness of `\sys` on the original `ATL*` language (`hasPast = false`)
       under standard memoryful CGS semantics (validity at position `0`).
    3. Unconditional weak completeness of `\sys` on the full `ATL*_lp` language under
       history-preserving semantics. -/
theorem main_theorem (n : Nat) :
    (∀ f : Formula n, Proves f → Valid.{u} f) ∧
    (∀ f : Formula n, f.hasPast = false →
      (∀ (game : Game.{u} n) (word : game.Path), game.Holds f word 0) → Proves f) ∧
    Calculus.WeakCompleteness.{u} n :=
  ⟨fun _ h => Calculus.soundness.{u} h,
   fun f hnp hv => original_weak_completeness_standard.{u} f hnp hv,
   weak_completeness.{u}⟩

end MainTheorems

end ATLstarPast.PastCompleteness
