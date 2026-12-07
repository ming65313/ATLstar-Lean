import ATLstarPast.OriginAndPastState
import ATLstarPast.CanonicalOrigin
import ATLstarPast.QueueProgress

/-! Section 7 of the paper: Relative layering (Lemma 7.1).
    Provides clean wrappers for the four progress schemata (P), (R), (S), (I)
    and constructs the finite good/transition layer decomposition for any
    Streett progress item relative to a parent certificate (J, T, Θ). -/
namespace ATLstarPast.RelativeLayering
open Expr Calculus BooleanReasoning TemporalDerivations OneStep
open LinearCompleteness CanonicalTypes OriginAndPastState QueueProgress
variable {n : Nat}
local notation "F" => Formula n

/-! ### Persist operator 𝒫(a, t, θ) and polarity flip -/

/-- Equation (2.1): `𝒫(a, t, θ) = (a U t) ∨ (G a ∧ θ)`. -/
def persist (a t theta : F) : F := disj (untilF a t) (conj (always a) theta)

def flipPol : Polarity → Polarity
  | .direct => .dual
  | .dual => .direct

theorem op_isState (pol : Polarity) (c : Coalition n) (a : F) :
    Formula.isState (op pol c a) = true := by
  cases pol <;> rfl

theorem op_flip_iff (pol : Polarity) (c : Coalition n) (a : F) :
    Proves (iffF (op (flipPol pol) c a) (neg (op pol c (neg a)))) := by
  cases pol with
  | direct =>
    exact tautology _ (by simp [flipPol, op, dual])
  | dual =>
    have dn : Proves (iffF (neg (neg a)) a) := tautology _ (by simp)
    have h := mapOp_iff .direct c dn
    exact fromOne h (by simp [flipPol, op, dual]; grind)

theorem op_top (pol : Polarity) (c : Coalition n) : Proves (op pol c (top : F)) := by
  cases pol with
  | direct => exact canTop c
  | dual => exact denies c (tautology _ (by simp))

theorem op_not_bot (pol : Polarity) (c : Coalition n) : Proves (neg (op pol c (bot : F))) := by
  cases pol with
  | direct => exact denies c (tautology _ (by simp))
  | dual =>
    have h : Proves (can c (neg (bot : F))) := canTop c
    exact fromOne h (by simp [op, dual])

theorem op_extract_state_only (pol : Polarity) (c : Coalition n) (a : Formula.State n) :
    Proves (iffF (op pol c a.val) a.val) := by
  have h1 := extractStateOp pol c a top
  have h2 := mapOp_iff pol c (tautology (iffF (conj a.val top) a.val) (by simp))
  have h3 := op_top pol c
  exact consequence
    [iffF (op pol c (conj a.val top)) (conj a.val (op pol c top)),
     iffF (op pol c (conj a.val top)) (op pol c a.val),
     op pol c top]
    (iffF (op pol c a.val) a.val)
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3)
    (by simp; grind)

/-! ### Wrappers for the four progress schemata (P), (R), (S), (I) -/

private def stateMap4 (a b c d : Formula.State n) : Nat → Formula.State n
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

private theorem progress_mem (pol : Polarity) (coal : Coalition n) (idx : Fin 4) :
    (progressRules n pol coal)[idx.val]'(by simp [progressRules]) ∈ rules n := by
  have h1 : (progressRules n pol coal)[idx.val]'(by simp [progressRules]) ∈
      progressRules n pol coal := List.getElem_mem _
  have h2 : (progressRules n pol coal)[idx.val]'(by simp [progressRules]) ∈
      coalitionRules coal := by
    cases pol <;> simp [coalitionRules, h1]
  simp only [rules, List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨coal, mem_coalitions coal, h2⟩))

/-- Progress schema (P): preserving ability before exit. -/
theorem ruleP (pol : Polarity) (coal : Coalition n) (a t : Formula.State n) (theta : F)
    (hShift : Proves (iffF (nextTime theta) theta)) :
    Proves (imp (op pol coal (persist a.val t.val theta))
      (op pol coal (persist (conj a.val (op pol coal (persist a.val t.val theta))) t.val theta))) := by
  let r := (progressRules n pol coal)[0]'(by simp [progressRules])
  have hmem := progress_mem pol coal ⟨0, by omega⟩
  have hraw := Derivable.infer r hmem (stateMap4 a t ⟨bot, rfl⟩ ⟨bot, rfl⟩) (fun _ => theta) (by
    intro p hp
    change p ∈ [_] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact hShift)
  cases pol <;> exact hraw

/-- Progress schema (R): preserving ability before residual change. -/
theorem ruleR (pol : Polarity) (coal : Coalition n) (d : Formula.State n) (alpha : F)
    (hStable : Proves (imp (neg d.val) (iffF alpha (nextTime alpha)))) :
    Proves (imp (op pol coal alpha)
      (op pol coal (persist (conj (op pol coal alpha) (neg d.val))
        (conj (op pol coal alpha) d.val) alpha))) := by
  let r := (progressRules n pol coal)[1]'(by simp [progressRules])
  have hmem := progress_mem pol coal ⟨1, by omega⟩
  have hraw := Derivable.infer r hmem (stateMap4 ⟨bot, rfl⟩ ⟨bot, rfl⟩ ⟨bot, rfl⟩ d)
    (fun _ => alpha) (by
      intro p hp
      change p ∈ [_] at hp
      obtain rfl := List.mem_singleton.mp hp
      exact hStable)
  cases pol <;> exact hraw

/-- Progress schema (S): extending a finite segment by one step. -/
theorem ruleS (pol : Polarity) (coal : Coalition n)
    (a g cState z : Formula.State n) (rho : F) :
    Proves (imp
      (op pol coal (disj (untilF a.val (disj g.val (conj cState.val (op pol coal (nextTime z.val))))) rho))
      (op pol coal (disj (untilF a.val (disj g.val (conj cState.val (nextTime z.val)))) rho))) := by
  let r := (progressRules n pol coal)[2]'(by simp [progressRules])
  have hmem := progress_mem pol coal ⟨2, by omega⟩
  have hraw := Derivable.infer r hmem (stateMap4 a g cState z) (fun _ => rho) (by
    intro p hp
    cases hp)
  cases pol <;> exact hraw

/-- Progress schema (I): repeated continuation (strategic induction). -/
theorem ruleI (pol : Polarity) (coal : Coalition n)
    (a g cState z : Formula.State n) (rho : F)
    (hza : Proves (imp z.val a.val))
    (hShift : Proves (iffF (nextTime rho) rho))
    (hStep : Proves (imp z.val (op pol coal
      (disj (untilF a.val (conj a.val g.val))
        (disj (untilF a.val (conj a.val (conj cState.val (nextTime z.val))))
          (conj (always a.val) rho)))))) :
    Proves (imp z.val (op pol coal
      (disj (untilF a.val (conj a.val g.val))
        (conj (always a.val) (disj (always (eventually cState.val)) rho))))) := by
  let r := (progressRules n pol coal)[3]'(by simp [progressRules])
  have hmem := progress_mem pol coal ⟨3, by omega⟩
  have hraw := Derivable.infer r hmem (stateMap4 a g cState z) (fun _ => rho) (by
    intro p hp
    change p ∈ [_, _, _] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hza
    · exact hShift
    · cases pol <;> exact hStep)
  cases pol <;> exact hraw

/-! ### Linear helper lemmas for Lemma 7.1 -/

private theorem least_nat {P : Nat → Prop} (h : ∃ m, P m) : ∃ m, P m ∧ ∀ j < m, ¬ P j := by
  classical
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : ∃ j, j < m ∧ P j
    · obtain ⟨j, hj, hp⟩ := hlt
      exact ih j hj hp
    · exact ⟨m, hm, fun j hj hp => hlt ⟨j, hj, hp⟩⟩

/-- Restricting `𝒫(J, T, Θ)` to `F₀ = J ∧ ¬q` with exit `T* = T ∨ (J ∧ q)`. -/
theorem persist_refine_q (J T q theta : F) :
    Proves (imp (persist J T theta) (persist (conj J (neg q)) (disj T (conj J q)) theta)) := by
  let f : F := imp (persist (.atom 0) (.atom 1) (.atom 3))
    (persist (conj (.atom 0) (neg (.atom 2))) (disj (.atom 1) (conj (.atom 0) (.atom 2))) (.atom 3))
  have lin : Linear f :=
    linearImp
      (linearDisj (.untilCase (.atom 0) (.atom 1)) (.conj (linearAlways (.atom 0)) (.atom 3)))
      (linearDisj (.untilCase (.conj (.atom 0) (.neg (.atom 2)))
        (linearDisj (.atom 1) (.conj (.atom 0) (.atom 2))))
        (.conj (linearAlways (.conj (.atom 0) (.neg (.atom 2)))) (.atom 3)))
  apply proves_subst_of_word_valid lin _
    (fun i => match i with | 0 => J | 1 => T | 2 => q | _ => theta)
  intro w k
  classical
  simp only [f, persist, holds_imp, holds_disj, holds_always, LinearWords.holds]
  rintro (⟨m, hkm, hTm, hJ⟩ | ⟨hGJ, hTh⟩)
  · by_cases hq : ∃ j, k ≤ j ∧ j < m ∧ w j 2
    · obtain ⟨j, ⟨hkj, hjm, hqj⟩, hmin⟩ := least_nat hq
      left
      refine ⟨j, hkj, Or.inr ⟨hJ j hkj hjm, hqj⟩, fun i hki hij => ⟨hJ i hki (by omega), fun hqi =>
        hmin i hij ⟨hki, by omega, hqi⟩⟩⟩
    · left
      refine ⟨m, hkm, Or.inl hTm, fun i hki him => ⟨hJ i hki him, fun hqi => hq ⟨i, hki, him, hqi⟩⟩⟩
  · by_cases hq : ∃ j, k ≤ j ∧ w j 2
    · obtain ⟨j, ⟨hkj, hqj⟩, hmin⟩ := least_nat hq
      left
      refine ⟨j, hkj, Or.inr ⟨hGJ j hkj, hqj⟩, fun i hki hij => ⟨hGJ i hki, fun hqi =>
        hmin i hij ⟨hki, hqi⟩⟩⟩
    · right
      exact ⟨fun j hkj => ⟨hGJ j hkj, fun hqj => hq ⟨j, hkj, hqj⟩⟩, hTh⟩

/-- Strengthening `𝒫(F0 ∧ ¬p ∧ Q, LB, Θ)` to `𝒫(F0 ∧ ¬p ∧ ¬tauB ∧ Q, LB, Θ)`
    when `F0 ∧ tauB → LB`. -/
private theorem persist_add_neg_tau (F0 p tauB Q LB theta : F)
    (hCover : Proves (imp (conj F0 tauB) LB)) :
    Proves (imp (persist (conj (conj F0 (neg p)) Q) LB theta)
      (persist (conj F0 (conj (neg p) (conj (neg tauB) Q))) LB theta)) := by
  have gCover : Proves (always (imp (conj F0 tauB) LB)) := necG hCover
  let f : F := imp (always (imp (conj (.atom 0) (.atom 2)) (.atom 4)))
    (imp (persist (conj (conj (.atom 0) (neg (.atom 1))) (.atom 3)) (.atom 4) (.atom 5))
      (persist (conj (.atom 0) (conj (neg (.atom 1)) (conj (neg (.atom 2)) (.atom 3))))
        (.atom 4) (.atom 5)))
  have lin : Linear f :=
    linearImp (linearAlways (linearImp (.conj (.atom 0) (.atom 2)) (.atom 4)))
      (linearImp
        (linearDisj (.untilCase (.conj (.conj (.atom 0) (.neg (.atom 1))) (.atom 3)) (.atom 4))
          (.conj (linearAlways (.conj (.conj (.atom 0) (.neg (.atom 1))) (.atom 3))) (.atom 5)))
        (linearDisj (.untilCase (.conj (.atom 0) (.conj (.neg (.atom 1)) (.conj (.neg (.atom 2)) (.atom 3)))) (.atom 4))
          (.conj (linearAlways (.conj (.atom 0) (.conj (.neg (.atom 1)) (.conj (.neg (.atom 2)) (.atom 3))))) (.atom 5))))
  have scheme : Proves (f.subst (fun i => match i with
      | 0 => F0 | 1 => p | 2 => tauB | 3 => Q | 4 => LB | _ => theta)) := by
    apply proves_subst_of_word_valid lin
    intro w k
    classical
    simp only [f, persist, holds_imp, holds_disj, holds_always, LinearWords.holds]
    intro hCov hPer
    rcases hPer with ⟨m, hkm, hLBm, hStay⟩ | ⟨hGStay, hTh⟩
    · obtain ⟨m', ⟨hkm', hLBm'⟩, hmin⟩ := least_nat (P := fun j => k ≤ j ∧ w j 4) ⟨m, hkm, hLBm⟩
      have hm'le : m' ≤ m := Nat.le_of_not_gt fun hgt => hmin m hgt ⟨hkm, hLBm⟩
      left
      refine ⟨m', hkm', hLBm', fun i hki him' => ?_⟩
      obtain ⟨⟨hF0, hnp⟩, hQ⟩ := hStay i hki (by omega)
      refine ⟨hF0, hnp, ?_, hQ⟩
      intro htau
      exact hmin i him' ⟨hki, hCov i hki ⟨hF0, htau⟩⟩
    · by_cases hLB : ∃ j, k ≤ j ∧ w j 4
      · obtain ⟨m', ⟨hkm', hLBm'⟩, hmin⟩ := least_nat hLB
        left
        refine ⟨m', hkm', hLBm', fun i hki him' => ?_⟩
        obtain ⟨⟨hF0, hnp⟩, hQ⟩ := hGStay i hki
        refine ⟨hF0, hnp, ?_, hQ⟩
        intro htau
        exact hmin i him' ⟨hki, hCov i hki ⟨hF0, htau⟩⟩
      · right
        refine ⟨fun i hki => ?_, hTh⟩
        obtain ⟨⟨hF0, hnp⟩, hQ⟩ := hGStay i hki
        refine ⟨hF0, hnp, ?_, hQ⟩
        intro htau
        exact hLB ⟨i, hki, hCov i hki ⟨hF0, htau⟩⟩
  exact gCover.mp scheme

/-- Unfolding `¬t ∧ 𝒫(a, t, θ) → X(a ∨ t)`. -/
theorem persist_step (a t theta : F) :
    Proves (imp (conj (neg t) (persist a t theta)) (nextTime (disj a t))) := by
  let f : F := imp (conj (neg (.atom 1)) (persist (.atom 0) (.atom 1) (.atom 2)))
    (nextTime (disj (.atom 0) (.atom 1)))
  have lin : Linear f :=
    linearImp (.conj (.neg (.atom 1))
      (linearDisj (.untilCase (.atom 0) (.atom 1)) (.conj (linearAlways (.atom 0)) (.atom 2))))
      (.next (linearDisj (.atom 0) (.atom 1)))
  apply proves_subst_of_word_valid lin _
    (fun i => match i with | 0 => a | 1 => t | _ => theta)
  intro w k
  simp only [f, persist, holds_imp, holds_disj, holds_always, LinearWords.holds]
  rintro ⟨hnt, ⟨m, hkm, htm, ha⟩ | ⟨hGa, _⟩⟩
  · have hlt : k < m := Nat.lt_of_le_of_ne hkm (fun heq => hnt (heq ▸ htm))
    by_cases heq : k + 1 = m
    · exact Or.inr (heq ▸ htm)
    · exact Or.inl (ha (k + 1) (by omega) (by omega))
  · exact Or.inl (hGa (k + 1) (by omega))

/-- If `¬t ∧ 𝒫(a, t, θ)` holds now, then `a` holds now. -/
private theorem persist_now (a t theta : F) :
    Proves (imp (conj (neg t) (persist a t theta)) a) := by
  let f : F := imp (conj (neg (.atom 1)) (persist (.atom 0) (.atom 1) (.atom 2))) (.atom 0)
  have lin : Linear f :=
    linearImp (.conj (.neg (.atom 1))
      (linearDisj (.untilCase (.atom 0) (.atom 1)) (.conj (linearAlways (.atom 0)) (.atom 2))))
      (.atom 0)
  apply proves_subst_of_word_valid lin _
    (fun i => match i with | 0 => a | 1 => t | _ => theta)
  intro w k
  simp only [f, persist, holds_imp, holds_disj, holds_always, LinearWords.holds]
  rintro ⟨hnt, ⟨m, hkm, htm, ha⟩ | ⟨hGa, _⟩⟩
  · have hlt : k < m := Nat.lt_of_le_of_ne hkm (fun heq => hnt (heq ▸ htm))
    exact ha k (Nat.le_refl _) hlt
  · exact hGa k (Nat.le_refl _)

/-- Dualizing `¬𝒫(F0 ∧ ¬p, LB, Θ)` into `((¬LB) U ((¬LB ∧ ¬F0) ∨ (¬LB ∧ F0 ∧ p))) ∨ (G(¬LB) ∧ ¬Θ)`. -/
private theorem neg_persist_to_opp (F0 p LB theta : F) :
    Proves (imp (neg (persist (conj F0 (neg p)) LB theta))
      (disj (untilF (neg LB) (disj (conj (neg LB) (neg F0)) (conj (neg LB) (conj F0 p))))
        (conj (always (neg LB)) (neg theta)))) := by
  let a : F := neg (.atom 2)
  let g : F := neg (.atom 0)
  let c : F := conj (.atom 0) (.atom 1)
  let f : F := imp (neg (persist (conj (.atom 0) (neg (.atom 1))) (.atom 2) (.atom 3)))
    (disj (untilF a (disj (conj a g) (conj a c))) (conj (always a) (neg (.atom 3))))
  have lin : Linear f :=
    linearImp (.neg (linearDisj (.untilCase (.conj (.atom 0) (.neg (.atom 1))) (.atom 2))
        (.conj (linearAlways (.conj (.atom 0) (.neg (.atom 1)))) (.atom 3))))
      (linearDisj (.untilCase (.neg (.atom 2))
          (linearDisj (.conj (.neg (.atom 2)) (.neg (.atom 0)))
            (.conj (.neg (.atom 2)) (.conj (.atom 0) (.atom 1)))))
        (.conj (linearAlways (.neg (.atom 2))) (.neg (.atom 3))))
  apply proves_subst_of_word_valid lin _
    (fun i => match i with | 0 => F0 | 1 => p | 2 => LB | _ => theta)
  intro w k
  classical
  simp only [f, a, g, c, persist, holds_imp, holds_disj, holds_always, LinearWords.holds]
  intro hNeg
  by_cases hLB : ∃ m, k ≤ m ∧ w m 2
  · obtain ⟨m0, ⟨hkm0, hLBm0⟩, hminLB⟩ := least_nat hLB
    have hFail : ∃ j, k ≤ j ∧ j < m0 ∧ ¬ (w j 0 ∧ ¬ w j 1) := by
      apply Classical.byContradiction
      intro hAll
      apply hNeg
      left
      refine ⟨m0, hkm0, hLBm0, fun j hkj hjm0 => ?_⟩
      exact Classical.byContradiction (fun hBad => hAll ⟨j, hkj, hjm0, hBad⟩)
    obtain ⟨j, hkj, hjm0, hBad⟩ := hFail
    left
    refine ⟨j, hkj, ?_, fun i hki hij => fun hLBi => hminLB i (by omega) ⟨hki, hLBi⟩⟩
    have hnLBj : ¬ w j 2 := fun hLBj => hminLB j hjm0 ⟨hkj, hLBj⟩
    by_cases hF0j : w j 0
    · right
      refine ⟨hnLBj, hF0j, Classical.byContradiction (fun hnp => hBad ⟨hF0j, hnp⟩)⟩
    · left
      exact ⟨hnLBj, hF0j⟩
  · have hGa : ∀ j, k ≤ j → ¬ w j 2 := fun j hkj hLBj => hLB ⟨j, hkj, hLBj⟩
    by_cases hFail : ∃ j, k ≤ j ∧ ¬ (w j 0 ∧ ¬ w j 1)
    · obtain ⟨j, hkj, hBad⟩ := hFail
      left
      refine ⟨j, hkj, ?_, fun i hki _ => hGa i hki⟩
      by_cases hF0j : w j 0
      · right
        refine ⟨hGa j hkj, hF0j, Classical.byContradiction (fun hnp => hBad ⟨hF0j, hnp⟩)⟩
      · left
        exact ⟨hGa j hkj, hF0j⟩
    · right
      refine ⟨hGa, fun hTh => hNeg (Or.inr ⟨fun j hkj =>
        Classical.byContradiction (fun hBad => hFail ⟨j, hkj, hBad⟩), hTh⟩)⟩

/-- Separating the finite disjunction inside `(S)` into the two finite branches of `(I)`. -/
private theorem split_until_disj (a g c rho : F) :
    Proves (imp (disj (untilF a (disj g c)) rho) (disj (untilF a g) (disj (untilF a c) rho))) := by
  let f : F := imp (disj (untilF (.atom 0) (disj (.atom 1) (.atom 2))) (.atom 3))
    (disj (untilF (.atom 0) (.atom 1)) (disj (untilF (.atom 0) (.atom 2)) (.atom 3)))
  have lin : Linear f :=
    linearImp (linearDisj (.untilCase (.atom 0) (linearDisj (.atom 1) (.atom 2))) (.atom 3))
      (linearDisj (.untilCase (.atom 0) (.atom 1))
        (linearDisj (.untilCase (.atom 0) (.atom 2)) (.atom 3)))
  apply proves_subst_of_word_valid lin _
    (fun i => match i with | 0 => a | 1 => g | 2 => c | _ => rho)
  intro w k
  simp only [f, holds_imp, holds_disj, LinearWords.holds]
  rintro (⟨m, hkm, hgm | hcm, ha⟩ | hr)
  · exact Or.inl ⟨m, hkm, hgm, ha⟩
  · exact Or.inr (Or.inl ⟨m, hkm, hcm, ha⟩)
  · exact Or.inr (Or.inr hr)

/-- Zero-step witness: `a ∧ g → a U (a ∧ g)`. -/
private theorem zero_step_until (a g : F) : Proves (imp (conj a g) (untilF a (conj a g))) := by
  let f : F := imp (conj (.atom 0) (.atom 1)) (untilF (.atom 0) (conj (.atom 0) (.atom 1)))
  have lin : Linear f :=
    linearImp (.conj (.atom 0) (.atom 1)) (.untilCase (.atom 0) (.conj (.atom 0) (.atom 1)))
  apply proves_subst_of_word_valid lin _ (fun i => if i = 0 then a else g)
  intro w k
  simp only [f, holds_imp, LinearWords.holds]
  intro h
  exact ⟨k, Nat.le_refl _, h, fun _ hi1 hi2 => by omega⟩

/-- The opponent's winning formula from `(I)` refutes `𝒫(F₀, T*, Θ)`. -/
private theorem opp_refutes_persist (a F0 Tstar p q theta : F)
    (hStreett : Proves (imp theta (imp (always (eventually p)) (always (eventually q)))))
    (hF0nq : Proves (imp F0 (neg q)))
    (hTa : Proves (imp Tstar (neg a))) :
    Proves (imp
      (disj (untilF a (conj a (neg F0)))
        (conj (always a) (disj (always (eventually (conj F0 p))) (neg theta))))
      (neg (persist F0 Tstar theta))) := by
  have gF0nq : Proves (always (imp F0 (neg q))) := necG hF0nq
  have gTa : Proves (always (imp Tstar (neg a))) := necG hTa
  let f : F :=
    imp (conj (imp (.atom 5) (imp (always (eventually (.atom 3))) (always (eventually (.atom 4)))))
      (conj (always (imp (.atom 1) (neg (.atom 4))))
        (always (imp (.atom 2) (neg (.atom 0))))))
      (imp
        (disj (untilF (.atom 0) (conj (.atom 0) (neg (.atom 1))))
          (conj (always (.atom 0))
            (disj (always (eventually (conj (.atom 1) (.atom 3)))) (neg (.atom 5)))))
        (neg (persist (.atom 1) (.atom 2) (.atom 5))))
  have lin : Linear f :=
    linearImp
      (.conj (linearImp (.atom 5) (linearImp (linearAlways (linearEventually (.atom 3)))
          (linearAlways (linearEventually (.atom 4)))))
        (.conj (linearAlways (linearImp (.atom 1) (.neg (.atom 4))))
          (linearAlways (linearImp (.atom 2) (.neg (.atom 0))))))
      (linearImp
        (linearDisj (.untilCase (.atom 0) (.conj (.atom 0) (.neg (.atom 1))))
          (.conj (linearAlways (.atom 0))
            (linearDisj (linearAlways (linearEventually (.conj (.atom 1) (.atom 3))))
              (.neg (.atom 5)))))
        (.neg (linearDisj (.untilCase (.atom 1) (.atom 2))
          (.conj (linearAlways (.atom 1)) (.atom 5)))))
  have scheme : Proves (f.subst (fun i => match i with
      | 0 => a | 1 => F0 | 2 => Tstar | 3 => p | 4 => q | _ => theta)) := by
    apply proves_subst_of_word_valid lin
    intro w k
    simp only [f, persist, holds_imp, holds_disj, holds_always, holds_eventually, LinearWords.holds]
    rintro ⟨hStr, hNq, hNT⟩ hOpp hPer
    rcases hOpp with ⟨m, hkm, ⟨ham, hnF0m⟩, ha⟩ | ⟨hGa, hInf⟩
    · rcases hPer with ⟨m', hkm', hTm', hF0⟩ | ⟨hGF0, _⟩
      · by_cases hlt : m' < m
        · exact hNT m' hkm' hTm' (ha m' hkm' hlt)
        · by_cases heq : m' = m
          · exact hNT m hkm (heq ▸ hTm') ham
          · exact hnF0m (hF0 m hkm (by omega))
      · exact hnF0m (hGF0 m hkm)
    · rcases hPer with ⟨m', hkm', hTm', _⟩ | ⟨hGF0, hTh⟩
      · exact hNT m' hkm' hTm' (hGa m' hkm')
      · rcases hInf with hGFc | hnTh
        · have hGFp : ∀ t, k ≤ t → ∃ j, t ≤ j ∧ w j 3 := by
            intro t hkt
            obtain ⟨j, htj, _, hpj⟩ := hGFc t hkt
            exact ⟨j, htj, hpj⟩
          obtain ⟨j, hkj, hqj⟩ := hStr hTh hGFp k (Nat.le_refl _)
          exact hNq j hkj (hGF0 j hkj) hqj
        · exact hnTh hTh
  have hBothG : Proves (conj (always (imp F0 (neg q))) (always (imp Tstar (neg a)))) :=
    fromTwo gF0nq gTa (fun _ x y => ⟨x, y⟩)
  have premises : Proves (conj (imp theta (imp (always (eventually p)) (always (eventually q))))
      (conj (always (imp F0 (neg q))) (always (imp Tstar (neg a))))) :=
    fromTwo hStreett hBothG (fun _ x y => ⟨x, y⟩)
  exact premises.mp scheme

/-! ### Round construction & Lemma 7.1 (Relative layering) -/

theorem disj_isState {a b : F} (ha : Formula.isState a = true) (hb : Formula.isState b = true) :
    Formula.isState (disj a b) = true := by
  simp only [disj, Formula.isState, Expr.isState, Bool.and_eq_true]
  exact ⟨ha, hb⟩

theorem conj_isState {a b : F} (ha : Formula.isState a = true) (hb : Formula.isState b = true) :
    Formula.isState (conj a b) = true := by
  simp only [Formula.isState, Expr.isState, Bool.and_eq_true]
  exact ⟨ha, hb⟩

theorem orList_isState {xs : List F} (h : ∀ x ∈ xs, Formula.isState x = true) :
    Formula.isState (orList xs) = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => exact h a (by simp)
    | cons b bs =>
      exact disj_isState (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

def F0 (J q : Formula.State n) : Formula.State n :=
  ⟨conj J.val (neg q.val), conj_isState J.property q.property⟩

def Tstar (J T q : Formula.State n) : Formula.State n :=
  ⟨disj T.val (conj J.val q.val), disj_isState T.property (conj_isState J.property q.property)⟩

def tauState (B : List F) (hB : ∀ t ∈ B, Formula.isState t = true) : Formula.State n :=
  ⟨orList B, orList_isState hB⟩

def LB (J T q : Formula.State n) (B : List F) (hB : ∀ t ∈ B, Formula.isState t = true) :
    Formula.State n :=
  ⟨disj (Tstar J T q).val (conj (F0 J q).val (tauState B hB).val),
    disj_isState (Tstar J T q).property (conj_isState (F0 J q).property (tauState B hB).property)⟩

def QB (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (B : List F) (hB : ∀ t ∈ B, Formula.isState t = true) : Formula.State n :=
  ⟨op pol coal (persist (conj (F0 J q).val (neg p.val)) (LB J T q B hB).val Theta),
    op_isState pol coal _⟩

def JB (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (B : List F) (hB : ∀ t ∈ B, Formula.isState t = true) : Formula.State n :=
  ⟨conj (F0 J q).val (conj (neg p.val) (conj (neg (tauState B hB).val)
    (QB pol coal J T p q Theta B hB).val)),
    conj_isState (F0 J q).property
      (conj_isState p.property (conj_isState (tauState B hB).property
        (QB pol coal J T p q Theta B hB).property))⟩

def transFormula (pol : Polarity) (coal : Coalition n) (J T q : Formula.State n)
    (B : List F) (hB : ∀ t ∈ B, Formula.isState t = true) : Formula.State n :=
  ⟨conj (F0 J q).val (op pol coal (nextTime (LB J T q B hB).val)),
    conj_isState (F0 J q).property (op_isState pol coal _)⟩

/-- Good layer certificate and one-step property (Equation 7.2). -/
theorem good_layer_cert (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n)
    (Theta : F) (hDisj : Proves (neg (conj J.val T.val)))
    (hShift : Proves (iffF (nextTime Theta) Theta))
    (B : List F) (hB : ∀ t ∈ B, t.isState = true) :
    Proves (imp (JB pol coal J T p q Theta B hB).val
      (op pol coal (persist (JB pol coal J T p q Theta B hB).val (LB J T q B hB).val Theta))) ∧
    Proves (imp (JB pol coal J T p q Theta B hB).val
      (op pol coal (nextTime (disj (JB pol coal J T p q Theta B hB).val (LB J T q B hB).val)))) := by
  let f0 := F0 J q
  let lb := LB J T q B hB
  let qb := QB pol coal J T p q Theta B hB
  let jb := JB pol coal J T p q Theta B hB
  let guard : Formula.State n := ⟨conj f0.val (neg p.val),
    Bool.and_eq_true_iff.mpr ⟨f0.property, p.property⟩⟩
  have hP := ruleP pol coal guard lb Theta hShift
  have hCover : Proves (imp (conj f0.val (tauState B hB).val) lb.val) :=
    tautology _ (by simp [lb, LB, f0]; grind)
  have hStr := mapOp pol coal
    (persist_add_neg_tau f0.val p.val (tauState B hB).val qb.val lb.val Theta hCover)
  have hCert : Proves (imp jb.val (op pol coal (persist jb.val lb.val Theta))) := by
    have hjbqb : Proves (imp jb.val qb.val) := tautology _ (by simp [jb, JB, qb])
    exact imp_trans hjbqb (imp_trans hP hStr)
  refine ⟨hCert, ?_⟩
  have hjbNotLB : Proves (imp jb.val (neg lb.val)) :=
    fromOne hDisj (by simp [jb, JB, lb, LB, F0, Tstar]; grind)
  have hExt := extractStateOp pol coal ⟨neg lb.val, lb.property⟩ (persist jb.val lb.val Theta)
  have hStep := mapOp pol coal (persist_step jb.val lb.val Theta)
  exact consequence
    [imp jb.val (op pol coal (persist jb.val lb.val Theta)),
     imp jb.val (neg lb.val),
     iffF (op pol coal (conj (neg lb.val) (persist jb.val lb.val Theta)))
          (conj (neg lb.val) (op pol coal (persist jb.val lb.val Theta))),
     imp (op pol coal (conj (neg lb.val) (persist jb.val lb.val Theta)))
         (op pol coal (nextTime (disj jb.val lb.val)))]
    (imp jb.val (op pol coal (nextTime (disj jb.val lb.val))))
    (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hCert
      · exact hjbNotLB
      · exact hExt
      · exact hStep)
    (by simp; grind)

/-- If a covered set `B` has no new good or transition base types, then every `F₀`-consistent
    base type is already in `B` (Coverage proof of Lemma 7.1). -/
theorem fixed_point_covers (base : List F)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (hDisj : Proves (neg (conj J.val T.val)))
    (hCert : Proves (imp J.val (op pol coal (persist J.val T.val Theta))))
    (hShift : Proves (iffF (nextTime Theta) Theta))
    (hStreett : Proves (imp Theta (imp (always (eventually p.val)) (always (eventually q.val)))))
    (B : List F) (hB : ∀ t ∈ B, t.isState = true)
    (hBSub : ∀ t ∈ B, t ∈ cubes base)
    (noGood : ∀ t ∈ cubes base, t ∉ B → ¬ Consistent (conj t (JB pol coal J T p q Theta B hB).val))
    (noTrans : ∀ t ∈ cubes base, t ∉ B →
      ¬ Consistent (conj t (transFormula pol coal J T q B hB).val)) :
    ∀ t ∈ cubes base, Consistent (conj t (F0 J q).val) → t ∈ B := by
  let f0 := F0 J q
  let tstar := Tstar J T q
  let tauB := tauState B hB
  let lb := LB J T q B hB
  let qb := QB pol coal J T p q Theta B hB
  let jb := JB pol coal J T p q Theta B hB
  let z : Formula.State n := ⟨conj f0.val (neg tauB.val),
    Bool.and_eq_true_iff.mpr ⟨f0.property, tauB.property⟩⟩
  let a : Formula.State n := ⟨neg lb.val, lb.property⟩
  let g : Formula.State n := ⟨neg f0.val, f0.property⟩
  let c : Formula.State n := ⟨conj f0.val p.val,
    Bool.and_eq_true_iff.mpr ⟨f0.property, p.property⟩⟩
  -- Step 1: F0 → M 𝒫(F0, T*, Θ)
  have hF0Cert : Proves (imp f0.val (op pol coal (persist f0.val tstar.val Theta))) :=
    imp_trans (tautology _ (by simp [f0, F0]; grind))
      (imp_trans hCert (mapOp pol coal (persist_refine_q J.val T.val q.val Theta)))
  -- Step 2: z ∧ Q_B → ¬p
  have hzNotLB : Proves (imp z.val (neg lb.val)) :=
    fromOne hDisj (by simp [z, lb, LB, f0, F0, Tstar]; grind)
  have hzQnp : Proves (imp (conj z.val qb.val) (neg p.val)) := by
    have hExt := extractStateOp pol coal ⟨neg lb.val, lb.property⟩
      (persist (conj f0.val (neg p.val)) lb.val Theta)
    have hNow := mapOp pol coal (persist_now (conj f0.val (neg p.val)) lb.val Theta)
    have hnp := mapOp pol coal (tautology (imp (conj f0.val (neg p.val)) (neg p.val)) (by simp))
    have hSt := op_extract_state_only pol coal ⟨neg p.val, p.property⟩
    exact consequence
      [imp z.val (neg lb.val),
       iffF (op pol coal (conj (neg lb.val) (persist (conj f0.val (neg p.val)) lb.val Theta)))
            (conj (neg lb.val) qb.val),
       imp (op pol coal (conj (neg lb.val) (persist (conj f0.val (neg p.val)) lb.val Theta)))
           (op pol coal (conj f0.val (neg p.val))),
       imp (op pol coal (conj f0.val (neg p.val))) (op pol coal (neg p.val)),
       iffF (op pol coal (neg p.val)) (neg p.val)]
      (imp (conj z.val qb.val) (neg p.val))
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact hzNotLB
        · exact hExt
        · exact hNow
        · exact hnp
        · exact hSt)
      (by simp; grind)
  -- Step 3: z → ¬Q_B and z → ¬P_M L_B by case split on cubes base
  have hzNotQ : Proves (imp z.val (neg qb.val)) := by
    have allCubes : Proves (imp (orList (cubes base)) (imp z.val (neg qb.val))) := by
      apply cases_left
      intro t ht
      by_cases hmem : t ∈ B
      · exact tautology _ (fun v => by
          simp only [eval_imp, eval_neg, z, tauB, tauState, eval_conj, eval_orList]
          intro htv ⟨_, hntau⟩ _
          exact hntau ⟨t, hmem, htv⟩)
      · have hno : Proves (neg (conj t jb.val)) := by
          have := noGood t ht hmem
          unfold Consistent at this
          exact Classical.byContradiction this
        exact fromTwo hno hzQnp (by simp [jb, JB, z]; grind)
    exact (cover base).mp allCubes
  have hzNotStep : Proves (imp z.val (neg (op pol coal (nextTime lb.val)))) := by
    have allCubes : Proves (imp (orList (cubes base)) (imp z.val (neg (op pol coal (nextTime lb.val))))) := by
      apply cases_left
      intro t ht
      by_cases hmem : t ∈ B
      · exact tautology _ (fun v => by
          simp only [eval_imp, eval_neg, z, tauB, tauState, eval_conj, eval_orList]
          intro htv ⟨_, hntau⟩ _
          exact hntau ⟨t, hmem, htv⟩)
      · have hno : Proves (neg (conj t (transFormula pol coal J T q B hB).val)) := by
          have := noTrans t ht hmem
          unfold Consistent at this
          exact Classical.byContradiction this
        exact fromOne hno (by simp [transFormula, z, f0]; grind)
    exact (cover base).mp allCubes
  -- Step 4: Dualize both to flipPol pol
  let opp := flipPol pol
  have hacStep : Proves (imp (conj a.val c.val) (op opp coal (nextTime a.val))) := by
    have hacToZ : Proves (imp (conj a.val c.val) z.val) :=
      tautology _ (by simp [a, c, z, lb, LB]; grind)
    have hDual := op_flip_iff pol coal (nextTime a.val)
    have hSwap : Proves (iffF (op pol coal (neg (nextTime a.val))) (op pol coal (nextTime lb.val))) :=
      mapOp_iff pol coal (fromOne (nextNot lb.val) (by simp [a]; grind))
    exact consequence
      [imp (conj a.val c.val) z.val,
       imp z.val (neg (op pol coal (nextTime lb.val))),
       iffF (op opp coal (nextTime a.val)) (neg (op pol coal (neg (nextTime a.val)))),
       iffF (op pol coal (neg (nextTime a.val))) (op pol coal (nextTime lb.val))]
      (imp (conj a.val c.val) (op opp coal (nextTime a.val)))
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact hacToZ
        · exact hzNotStep
        · exact hDual
        · exact hSwap)
      (by simp; grind)
  -- Step 5: From z → ¬Q_B, derive z → M̄(a U (a∧g) ∨ a U (a∧c∧Xa) ∨ (Ga ∧ ¬Θ)) via (S)
  have hzOpp : Proves (imp z.val (op opp coal
      (disj (untilF a.val (conj a.val g.val))
        (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
          (conj (always a.val) (neg Theta)))))) := by
    have hDualQ := op_flip_iff pol coal (neg (persist (conj f0.val (neg p.val)) lb.val Theta))
    have hDN := mapOp_iff pol coal (tautology
      (iffF (neg (neg (persist (conj f0.val (neg p.val)) lb.val Theta)))
            (persist (conj f0.val (neg p.val)) lb.val Theta)) (by simp))
    have hzNegPer : Proves (imp z.val (op opp coal (neg (persist (conj f0.val (neg p.val)) lb.val Theta)))) :=
      consequence
        [imp z.val (neg qb.val),
         iffF (op opp coal (neg (persist (conj f0.val (neg p.val)) lb.val Theta)))
              (neg (op pol coal (neg (neg (persist (conj f0.val (neg p.val)) lb.val Theta))))),
         iffF (op pol coal (neg (neg (persist (conj f0.val (neg p.val)) lb.val Theta)))) qb.val]
        (imp z.val (op opp coal (neg (persist (conj f0.val (neg p.val)) lb.val Theta))))
        (by
          intro f hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact hzNotQ
          · exact hDualQ
          · exact hDN)
        (by simp; grind)
    have hToOpp := mapOp opp coal (neg_persist_to_opp f0.val p.val lb.val Theta)
    have hEnd : Proves (imp (disj (conj a.val g.val) (conj a.val c.val))
        (disj (conj a.val g.val) (conj (conj a.val c.val) (op opp coal (nextTime a.val))))) :=
      fromOne hacStep (by simp; grind)
    have hPutS := mapOp opp coal (fromOne (mapUntil (tautology (imp a.val a.val) (by simp)) hEnd)
      (by simp; grind) :
      Proves (imp
        (disj (untilF a.val (disj (conj a.val g.val) (conj a.val c.val)))
              (conj (always a.val) (neg Theta)))
        (disj (untilF a.val (disj (conj a.val g.val)
              (conj (conj a.val c.val) (op opp coal (nextTime a.val)))))
              (conj (always a.val) (neg Theta)))))
    let agState : Formula.State n := ⟨conj a.val g.val,
      Bool.and_eq_true_iff.mpr ⟨a.property, g.property⟩⟩
    let acState : Formula.State n := ⟨conj a.val c.val,
      Bool.and_eq_true_iff.mpr ⟨a.property, c.property⟩⟩
    have hApplyS := ruleS opp coal a agState acState a (conj (always a.val) (neg Theta))
    have hReassoc : Proves (imp
        (disj (untilF a.val (disj agState.val (conj acState.val (nextTime a.val))))
              (conj (always a.val) (neg Theta)))
        (disj (untilF a.val (conj a.val g.val))
          (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
                (conj (always a.val) (neg Theta))))) := by
      have h1 := split_until_disj a.val agState.val (conj acState.val (nextTime a.val))
        (conj (always a.val) (neg Theta))
      have h2 := mapUntil (tautology (imp a.val a.val) (by simp))
        (tautology (imp (conj acState.val (nextTime a.val))
          (conj a.val (conj c.val (nextTime a.val)))) (by simp [acState]; grind))
      exact fromTwo h1 h2 (by simp [agState]; grind)
    exact imp_trans hzNegPer
      (imp_trans hToOpp (imp_trans hPutS (imp_trans hApplyS (mapOp opp coal hReassoc))))
  -- Step 6: Combine with zero-step `a ∧ g` to get the premise of (I) for `a`
  have hagOpp : Proves (imp (conj a.val g.val) (op opp coal
      (disj (untilF a.val (conj a.val g.val))
        (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
              (conj (always a.val) (neg Theta)))))) := by
    let agState : Formula.State n := ⟨conj a.val g.val,
      Bool.and_eq_true_iff.mpr ⟨a.property, g.property⟩⟩
    have hSt := op_extract_state_only opp coal agState
    have hZero := mapOp opp coal (fromOne (zero_step_until a.val g.val) (by simp [agState]; grind) :
      Proves (imp agState.val
        (disj (untilF a.val (conj a.val g.val))
          (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
                (conj (always a.val) (neg Theta))))))
    exact imp_trans (iff_mpr hSt) hZero
  have haStep : Proves (imp a.val (op opp coal
      (disj (untilF a.val (conj a.val g.val))
        (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
              (conj (always a.val) (neg Theta)))))) := by
    have haCases : Proves (imp a.val (disj z.val (conj a.val g.val))) :=
      tautology _ (by simp [a, z, g, lb, LB]; grind)
    exact consequence
      [imp a.val (disj z.val (conj a.val g.val)),
       imp z.val (op opp coal (disj (untilF a.val (conj a.val g.val))
         (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
               (conj (always a.val) (neg Theta))))),
       imp (conj a.val g.val) (op opp coal (disj (untilF a.val (conj a.val g.val))
         (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
               (conj (always a.val) (neg Theta)))))]
      (imp a.val (op opp coal (disj (untilF a.val (conj a.val g.val))
        (disj (untilF a.val (conj a.val (conj c.val (nextTime a.val))))
              (conj (always a.val) (neg Theta))))))
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact haCases
        · exact hzOpp
        · exact hagOpp)
      (by simp; grind)
  -- Step 7: Apply (I) and refute `z`
  have hShiftNeg : Proves (iffF (nextTime (neg Theta)) (neg Theta)) :=
    fromTwo (nextNot Theta) hShift (by simp; grind)
  have hI := ruleI opp coal a g c a (neg Theta) (tautology _ (by simp)) hShiftNeg haStep
  have hRef := mapOp opp coal (opp_refutes_persist a.val f0.val tstar.val p.val q.val Theta
    hStreett (tautology _ (by simp [f0, F0])) (tautology _ (by simp [a, lb, LB]; grind)))
  have hFlip := op_flip_iff pol coal (neg (persist f0.val tstar.val Theta))
  have hDN2 := mapOp_iff pol coal (tautology
    (iffF (neg (neg (persist f0.val tstar.val Theta))) (persist f0.val tstar.val Theta)) (by simp))
  have hNoZ : Proves (neg z.val) :=
    consequence
      [imp z.val a.val,
       imp a.val (op opp coal (neg (persist f0.val tstar.val Theta))),
       iffF (op opp coal (neg (persist f0.val tstar.val Theta)))
            (neg (op pol coal (neg (neg (persist f0.val tstar.val Theta))))),
       iffF (op pol coal (neg (neg (persist f0.val tstar.val Theta))))
            (op pol coal (persist f0.val tstar.val Theta)),
       imp z.val f0.val,
       imp f0.val (op pol coal (persist f0.val tstar.val Theta))]
      (neg z.val)
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hzNotLB
        · exact imp_trans hI hRef
        · exact hFlip
        · exact hDN2
        · exact tautology _ (by simp [z]; grind)
        · exact hF0Cert)
      (by simp; grind)
  -- Step 8: Every F0-consistent base cube must be in B
  intro t ht hCons
  apply Classical.byContradiction
  intro hNotIn
  have hImp : Proves (imp (conj t f0.val) (orList B)) := by
    have h1 : Proves (imp f0.val (orList B)) := fromOne hNoZ (by simp [z, tauB, tauState])
    exact fromOne h1 (by simp; grind)
  obtain ⟨v, ⟨htv, hf0v⟩, hRules⟩ := assignment hCons [imp (conj t f0.val) (orList B)]
    (by simpa using hImp)
  have hOr : eval v (orList B) := (eval_imp ..).mp (hRules _ List.mem_cons_self) ⟨htv, hf0v⟩
  obtain ⟨t', ht'B, ht'v⟩ := (eval_orList v B).mp hOr
  have hEq : t = t' := cube_unique ht (hBSub t' ht'B) v htv ht'v
  exact hNotIn (hEq ▸ ht'B)

/-! ### Complete Round Iteration and Lemma 7.1 Packaging -/

/-- A single round adds new good cubes `S_B` and then new transition cubes `U_B`. -/
structure RoundState (base : List F) where
  covered : List F
  sub : ∀ t ∈ covered, t ∈ cubes base
  isState : ∀ t ∈ covered, t.isState = true

noncomputable def nextGood (base : List F) (pol : Polarity) (coal : Coalition n)
    (J T p q : Formula.State n) (Theta : F) (st : RoundState base) : List F := by
  classical
  exact (cubes base).filter (fun t =>
    decide (t ∉ st.covered ∧ Consistent (conj t (JB pol coal J T p q Theta st.covered st.isState).val)))

private theorem nextGood_sub (base : List F) (pol : Polarity) (coal : Coalition n)
    (J T p q : Formula.State n) (Theta : F) (st : RoundState base) :
    ∀ t ∈ nextGood base pol coal J T p q Theta st, t ∈ cubes base := by
  classical
  intro t ht
  exact (List.mem_filter.mp ht).1

private theorem nextGood_state (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (st : RoundState base) :
    ∀ t ∈ nextGood base pol coal J T p q Theta st, t.isState = true :=
  fun t ht => CanonicalStrategy.cube_state base baseState
    (nextGood_sub base pol coal J T p q Theta st t ht)

noncomputable def afterGood (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (st : RoundState base) : RoundState base where
  covered := st.covered ++ nextGood base pol coal J T p q Theta st
  sub := fun t ht => (List.mem_append.mp ht).elim (st.sub t)
    (nextGood_sub base pol coal J T p q Theta st t)
  isState := fun t ht => (List.mem_append.mp ht).elim (st.isState t)
    (nextGood_state base baseState pol coal J T p q Theta st t)

noncomputable def nextTrans (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (st : RoundState base) : List F := by
  classical
  let mid := afterGood base baseState pol coal J T p q Theta st
  exact (cubes base).filter (fun t =>
    decide (t ∉ mid.covered ∧
      Consistent (conj t (transFormula pol coal J T q mid.covered mid.isState).val)))

private theorem nextTrans_sub (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (st : RoundState base) :
    ∀ t ∈ nextTrans base baseState pol coal J T p q Theta st, t ∈ cubes base := by
  classical
  intro t ht
  exact (List.mem_filter.mp ht).1

private theorem nextTrans_state (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (st : RoundState base) :
    ∀ t ∈ nextTrans base baseState pol coal J T p q Theta st, t.isState = true :=
  fun t ht => CanonicalStrategy.cube_state base baseState
    (nextTrans_sub base baseState pol coal J T p q Theta st t ht)

noncomputable def nextRound (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (st : RoundState base) : RoundState base :=
  let mid := afterGood base baseState pol coal J T p q Theta st
  let tr := nextTrans base baseState pol coal J T p q Theta st
  { covered := mid.covered ++ tr
    sub := fun t ht => (List.mem_append.mp ht).elim (mid.sub t)
      (nextTrans_sub base baseState pol coal J T p q Theta st t)
    isState := fun t ht => (List.mem_append.mp ht).elim (mid.isState t)
      (nextTrans_state base baseState pol coal J T p q Theta st t) }

noncomputable def roundAt (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F) :
    Nat → RoundState base
  | 0 => ⟨[], (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | r + 1 => nextRound base baseState pol coal J T p q Theta
      (roundAt base baseState pol coal J T p q Theta r)

private theorem round_mono_mem (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    {r1 r2 : Nat} (hle : r1 ≤ r2) {t : F}
    (ht : t ∈ (roundAt base baseState pol coal J T p q Theta r1).covered) :
    t ∈ (roundAt base baseState pol coal J T p q Theta r2).covered := by
  induction hle with
  | refl => exact ht
  | @step m _ ih =>
    simp only [roundAt, nextRound, afterGood, List.mem_append]
    exact Or.inl (Or.inl ih)

private theorem count_covered_le (xs : List F) (B : List F) :
    (xs.filter (fun t => decide (t ∈ B))).length ≤ xs.length :=
  List.length_filter_le _ _

private theorem count_covered_mono {xs B1 B2 : List F}
    (hSub : ∀ t ∈ B1, t ∈ B2) :
    (xs.filter (fun t => decide (t ∈ B1))).length ≤
    (xs.filter (fun t => decide (t ∈ B2))).length := by
  classical
  induction xs with
  | nil => simp
  | cons b ys ih =>
    simp only [List.filter_cons]
    by_cases hb1 : b ∈ B1
    · have hb2 := hSub b hb1
      simp only [hb1, hb2, decide_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases hb2 : b ∈ B2
      · simp only [hb1, hb2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        omega
      · simp only [hb1, hb2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem count_covered_strict {xs B1 B2 : List F}
    (hSub : ∀ t ∈ B1, t ∈ B2) {x : F} (hx : x ∈ xs) (hx1 : x ∉ B1) (hx2 : x ∈ B2) :
    (xs.filter (fun t => decide (t ∈ B1))).length <
    (xs.filter (fun t => decide (t ∈ B2))).length := by
  classical
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hx1, hx2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      have hle := count_covered_mono (xs := xs) hSub
      omega
    · have hih := ih hmem
      by_cases ha1 : a ∈ B1
      · have ha2 := hSub a ha1
        simp only [ha1, ha2, decide_true, ↓reduceIte, List.length_cons]
        omega
      · by_cases ha2 : a ∈ B2
        · simp only [ha1, ha2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          omega
        · simp only [ha1, ha2, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hih

/-- Pigeonhole: within `(cubes base).length` rounds, the round iteration hits a fixed point. -/
theorem round_stabilizes (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F) :
    ∃ r ≤ (cubes base).length,
      nextGood base pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta r) = [] ∧
      nextTrans base baseState pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta r) = [] := by
  classical
  let count (k : Nat) : Nat :=
    ((cubes base).filter (fun t =>
      decide (t ∈ (roundAt base baseState pol coal J T p q Theta k).covered))).length
  apply Classical.byContradiction
  intro hNone
  have hInc : ∀ k ≤ (cubes base).length, count k < count (k + 1) := by
    intro k hk
    have hNotEmpty : nextGood base pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) ≠ [] ∨
        nextTrans base baseState pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) ≠ [] := by
      apply Classical.byContradiction
      intro hBoth
      have hG : nextGood base pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) = [] :=
        Classical.byContradiction (fun hne => hBoth (Or.inl hne))
      have hT : nextTrans base baseState pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) = [] :=
        Classical.byContradiction (fun hne => hBoth (Or.inr hne))
      exact hNone ⟨k, hk, hG, hT⟩
    have hSub : ∀ t ∈ (roundAt base baseState pol coal J T p q Theta k).covered,
        t ∈ (roundAt base baseState pol coal J T p q Theta (k + 1)).covered :=
      fun t ht => round_mono_mem base baseState pol coal J T p q Theta (Nat.le_succ k) ht
    rcases hNotEmpty with hG | hT
    · cases hList : nextGood base pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) with
      | nil => exact (hG hList).elim
      | cons x xs =>
        have hxMem : x ∈ nextGood base pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) := by
          rw [hList]; exact List.mem_cons_self
        have hxInfo := List.mem_filter.mp hxMem
        have hxNotIn : x ∉ (roundAt base baseState pol coal J T p q Theta k).covered :=
          (of_decide_eq_true hxInfo.2).1
        have hxInNext : x ∈ (roundAt base baseState pol coal J T p q Theta (k + 1)).covered := by
          simp only [roundAt, nextRound, afterGood, List.mem_append]
          exact Or.inl (Or.inr hxMem)
        exact count_covered_strict hSub hxInfo.1 hxNotIn hxInNext
    · cases hList : nextTrans base baseState pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) with
      | nil => exact (hT hList).elim
      | cons x xs =>
        have hxMem : x ∈ nextTrans base baseState pol coal J T p q Theta (roundAt base baseState pol coal J T p q Theta k) := by
          rw [hList]; exact List.mem_cons_self
        have hxInfo := List.mem_filter.mp hxMem
        have hxNotMid : x ∉ (afterGood base baseState pol coal J T p q Theta
            (roundAt base baseState pol coal J T p q Theta k)).covered :=
          (of_decide_eq_true hxInfo.2).1
        have hxNotIn : x ∉ (roundAt base baseState pol coal J T p q Theta k).covered :=
          fun h => hxNotMid (List.mem_append_left _ h)
        have hxInNext : x ∈ (roundAt base baseState pol coal J T p q Theta (k + 1)).covered := by
          simp only [roundAt, nextRound, List.mem_append]
          exact Or.inr hxMem
        exact count_covered_strict hSub hxInfo.1 hxNotIn hxInNext
  have hLower : ∀ k ≤ (cubes base).length + 1, k ≤ count k := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hInc k (by omega)
      omega
  have hBot := hLower ((cubes base).length + 1) (Nat.le_refl _)
  have hTop : count ((cubes base).length + 1) ≤ (cubes base).length :=
    count_covered_le (cubes base) _
  omega

/-- Packaged output of Lemma 7.1 (Relative layering) for a parent certificate `(J, T, Θ)`
    and Streett pair `(p, q)`. -/
structure LayerDecomposition (base : List F) (pol : Polarity) (coal : Coalition n)
    (J T p q : Formula.State n) (Theta : F) where
  /-- Round state before round `r`. -/
  before : Nat → RoundState base
  /-- Round state after good layer of round `r` (before transition layer). -/
  mid : Nat → RoundState base
  /-- Assigned level for every `F₀`-consistent base cube. -/
  level : F → Level
  /-- Every `F₀`-consistent base cube is assigned either a good or transition level. -/
  assigned : ∀ t ∈ cubes base, Consistent (conj t (F0 J q).val) →
    match level t with
    | .good r =>
        t ∉ (before r).covered ∧
        Consistent (conj t (JB pol coal J T p q Theta (before r).covered (before r).isState).val)
    | .transition r =>
        t ∉ (mid r).covered ∧
        Consistent (conj t (transFormula pol coal J T q (mid r).covered (mid r).isState).val)
  /-- Every cube in `before r` has strictly smaller level index than `.good r`. -/
  before_lt : ∀ r, ∀ t ∈ (before r).covered,
    (level t).index < (Level.good r).index ∧ Consistent (conj t (F0 J q).val)
  /-- Every cube in `mid r` has strictly smaller level index than `.transition r`. -/
  mid_lt : ∀ r, ∀ t ∈ (mid r).covered,
    (level t).index < (Level.transition r).index ∧ Consistent (conj t (F0 J q).val)
  /-- Good layer certificate and one-step property (Equation 7.2) for every round `r`. -/
  good_cert : ∀ r,
    let jb := JB pol coal J T p q Theta (before r).covered (before r).isState
    let lb := LB J T q (before r).covered (before r).isState
    Proves (imp jb.val (op pol coal (persist jb.val lb.val Theta))) ∧
    Proves (imp jb.val (op pol coal (nextTime (disj jb.val lb.val)))) ∧
    Proves (imp jb.val (conj (F0 J q).val (neg p.val))) ∧
    Proves (neg (conj jb.val lb.val))

/-- Lemma 7.1 (Relative layering): existence of the complete layer decomposition. -/
noncomputable def buildLayers (base : List F) (baseState : ∀ f ∈ base, f.isState = true)
    (pol : Polarity) (coal : Coalition n) (J T p q : Formula.State n) (Theta : F)
    (hDisj : Proves (neg (conj J.val T.val)))
    (hCert : Proves (imp J.val (op pol coal (persist J.val T.val Theta))))
    (hShift : Proves (iffF (nextTime Theta) Theta))
    (hStreett : Proves (imp Theta (imp (always (eventually p.val)) (always (eventually q.val))))) :
    LayerDecomposition base pol coal J T p q Theta := by
  classical
  let bef := roundAt base baseState pol coal J T p q Theta
  let mid := fun r => afterGood base baseState pol coal J T p q Theta (bef r)
  -- Find the fixed-point round R
  have hStab := round_stabilizes base baseState pol coal J T p q Theta
  let R := Classical.choose hStab
  have hRspec := Classical.choose_spec hStab
  have hNoGood : ∀ t ∈ cubes base, t ∉ (bef R).covered →
      ¬ Consistent (conj t (JB pol coal J T p q Theta (bef R).covered (bef R).isState).val) := by
    intro t ht hNot hCons
    have hMem : t ∈ nextGood base pol coal J T p q Theta (bef R) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hNot, hCons⟩⟩
    rw [hRspec.2.1] at hMem
    cases hMem
  have hMidEq : (mid R).covered = (bef R).covered := by
    change (bef R).covered ++ nextGood base pol coal J T p q Theta (bef R) = (bef R).covered
    rw [hRspec.2.1, List.append_nil]
  have hNoTrans : ∀ t ∈ cubes base, t ∉ (bef R).covered →
      ¬ Consistent (conj t (transFormula pol coal J T q (bef R).covered (bef R).isState).val) := by
    intro t ht hNot hCons
    have hNotMid : t ∉ (mid R).covered := hMidEq.symm ▸ hNot
    have hConsMid : Consistent (conj t (transFormula pol coal J T q (mid R).covered (mid R).isState).val) := by
      simpa only [transFormula, LB, tauState, hMidEq] using hCons
    have hMem : t ∈ nextTrans base baseState pol coal J T p q Theta (bef R) :=
      List.mem_filter.mpr ⟨ht, decide_eq_true ⟨hNotMid, hConsMid⟩⟩
    rw [hRspec.2.2] at hMem
    cases hMem
  have hCovers : ∀ t ∈ cubes base, Consistent (conj t (F0 J q).val) → t ∈ (bef R).covered :=
    fixed_point_covers base pol coal J T p q Theta hDisj hCert hShift hStreett
      (bef R).covered (bef R).isState (bef R).sub hNoGood hNoTrans
  -- Every cube in (bef r).covered has a unique first round where it enters
  have hFirst : ∀ t, (∃ r, t ∈ (bef (r + 1)).covered) →
      ∃ r, t ∈ (bef (r + 1)).covered ∧ t ∉ (bef r).covered := by
    intro t hex
    obtain ⟨r, hr, hmin⟩ := least_nat (P := fun r => t ∈ (bef (r + 1)).covered) hex
    refine ⟨r, hr, ?_⟩
    cases r with
    | zero => intro h; cases h
    | succ r' => exact hmin r' (Nat.lt_succ_self r')
  let firstRound (t : F) : Nat :=
    if h : ∃ r, t ∈ (bef (r + 1)).covered then Classical.choose (hFirst t h) else 0
  let levelFn (t : F) : Level :=
    if t ∈ (mid (firstRound t)).covered then .good (firstRound t) else .transition (firstRound t)
  have firstRound_spec : ∀ t, (∃ r, t ∈ (bef (r + 1)).covered) →
      t ∈ (bef (firstRound t + 1)).covered ∧ t ∉ (bef (firstRound t)).covered := by
    intro t hex
    simpa [firstRound, hex] using Classical.choose_spec (hFirst t hex)
  have firstRound_le : ∀ t r, t ∈ (bef r).covered →
      (∃ k, t ∈ (bef (k + 1)).covered) ∧ firstRound t < r := by
    intro t r ht
    cases r with
    | zero => cases ht
    | succ r' =>
      have hex : ∃ k, t ∈ (bef (k + 1)).covered := ⟨r', ht⟩
      refine ⟨hex, ?_⟩
      apply Classical.byContradiction
      intro hge
      have hle : r' + 1 ≤ firstRound t := by omega
      exact (firstRound_spec t hex).2 (round_mono_mem base baseState pol coal J T p q Theta hle ht)
  have firstRound_mid_le : ∀ t r, t ∈ (mid r).covered →
      (∃ k, t ∈ (bef (k + 1)).covered) ∧
      (firstRound t < r ∨ (firstRound t = r ∧ t ∈ nextGood base pol coal J T p q Theta (bef r))) := by
    intro t r ht
    have hInNext : t ∈ (bef (r + 1)).covered := List.mem_append_left _ ht
    have hex : ∃ k, t ∈ (bef (k + 1)).covered := ⟨r, hInNext⟩
    refine ⟨hex, ?_⟩
    have hlt : firstRound t < r + 1 := (firstRound_le t (r + 1) hInNext).2
    by_cases heq : firstRound t = r
    · right
      refine ⟨heq, ?_⟩
      rcases List.mem_append.mp ht with hOld | hNew
      · exact ((firstRound_spec t hex).2 (heq.symm ▸ hOld)).elim
      · exact hNew
    · left; omega
  have good_implies_F0 : ∀ t r, t ∈ nextGood base pol coal J T p q Theta (bef r) →
      Consistent (conj t (F0 J q).val) := by
    intro t r ht
    have hCons := (of_decide_eq_true (List.mem_filter.mp ht).2).2
    exact hCons.consequence (tautology _ (by simp [JB]; grind))
  have trans_implies_F0 : ∀ t r, t ∈ nextTrans base baseState pol coal J T p q Theta (bef r) →
      Consistent (conj t (F0 J q).val) := by
    intro t r ht
    have hCons := (of_decide_eq_true (List.mem_filter.mp ht).2).2
    exact hCons.consequence (tautology _ (by simp [transFormula]; grind))
  have covered_implies_F0 : ∀ r t, t ∈ (bef r).covered → Consistent (conj t (F0 J q).val) := by
    intro r
    induction r with
    | zero => intro _ h; cases h
    | succ r ih =>
      intro t ht
      simp only [bef, roundAt, nextRound, afterGood, List.mem_append] at ht
      rcases ht with (hOld | hG) | hT
      · exact ih t hOld
      · exact good_implies_F0 t r hG
      · exact trans_implies_F0 t r hT
  have mid_implies_F0 : ∀ r t, t ∈ (mid r).covered → Consistent (conj t (F0 J q).val) := by
    intro r t ht
    rcases List.mem_append.mp ht with hOld | hG
    · exact covered_implies_F0 r t hOld
    · exact good_implies_F0 t r hG
  refine
    { before := bef
      mid := mid
      level := levelFn
      assigned := ?_
      before_lt := ?_
      mid_lt := ?_
      good_cert := ?_ }
  · intro t ht hCons
    have hInR := hCovers t ht hCons
    obtain ⟨hex, _⟩ := firstRound_le t R hInR
    obtain ⟨hInSucc, hNotBef⟩ := firstRound_spec t hex
    let r := firstRound t
    have hsplit : t ∈ (mid r).covered ∨ t ∈ nextTrans base baseState pol coal J T p q Theta (bef r) :=
      List.mem_append.mp hInSucc
    by_cases hInMid : t ∈ (mid r).covered
    · dsimp only [levelFn]
      rw [ite_eq_left hInMid]
      have hInGood : t ∈ nextGood base pol coal J T p q Theta (bef r) :=
        (List.mem_append.mp hInMid).resolve_left hNotBef
      exact ⟨hNotBef, (of_decide_eq_true (List.mem_filter.mp hInGood).2).2⟩
    · dsimp only [levelFn]
      rw [ite_eq_right hInMid]
      have hInTrans : t ∈ nextTrans base baseState pol coal J T p q Theta (bef r) :=
        hsplit.resolve_left hInMid
      exact ⟨hInMid, (of_decide_eq_true (List.mem_filter.mp hInTrans).2).2⟩
  · intro r t ht
    obtain ⟨_, hlt⟩ := firstRound_le t r ht
    refine ⟨?_, covered_implies_F0 r t ht⟩
    dsimp only [levelFn]
    split <;> simp only [Level.index] <;> omega
  · intro r t ht
    obtain ⟨_, hcase⟩ := firstRound_mid_le t r ht
    refine ⟨?_, mid_implies_F0 r t ht⟩
    rcases hcase with hlt | ⟨heq, hG⟩
    · dsimp only [levelFn]
      split <;> simp only [Level.index] <;> omega
    · have hInMid : t ∈ (mid (firstRound t)).covered := by
        rw [heq]; exact List.mem_append_right _ hG
      dsimp only [levelFn]
      rw [ite_eq_left hInMid]
      simp only [Level.index, heq]
      omega
  · intro r
    obtain ⟨h1, h2⟩ := good_layer_cert pol coal J T p q Theta hDisj hShift
      (bef r).covered (bef r).isState
    refine ⟨h1, h2, tautology _ (by simp [JB]; grind), ?_⟩
    exact fromOne hDisj (by simp [JB, LB, F0, Tstar]; grind)

end ATLstarPast.RelativeLayering

