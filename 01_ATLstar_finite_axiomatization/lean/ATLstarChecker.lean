import ATLstarMain

/-! Correctness of the executable proof checker relative to `Provable`.
This module concerns finite derivations, independently of CGS semantics. -/
namespace ATLstar

universe u

variable {n : Nat}

/-- One replay step succeeds when every required formula is already available. -/
theorem replay_cons_of {r : Instruction n} {premises : List (Formula n)}
    {a : Formula n} {prior : List (Formula n)} {rest : List (Instruction n)}
    (hexpand : expand r = some (premises, a))
    (hready : ∀ b ∈ premises, b ∈ prior) :
    replay prior (r :: rest) = replay (a :: prior) rest := by
  simp [replay, hexpand, guard]
  rw [ite_eq_left hready]
  rfl

/-- Recover the expanded rule and its available premises from a successful step. -/
theorem replay_cons_inv {r : Instruction n} {rest : List (Instruction n)}
    {prior final : List (Formula n)}
    (h : replay prior (r :: rest) = some final) :
    ∃ premises a, expand r = some (premises, a) ∧
      (∀ b ∈ premises, b ∈ prior) ∧ replay (a :: prior) rest = some final := by
  cases hexpand : expand r with
  | none => simp [replay, hexpand] at h
  | some clause =>
    rcases clause with ⟨premises, a⟩
    by_cases ready : ∀ b ∈ premises, b ∈ prior
    · exact ⟨premises, a, rfl, ready, (replay_cons_of hexpand ready) ▸ h⟩
    · simp [replay, hexpand, guard, ready] at h
      cases h

/-- Concatenating two successful scripts composes their replays. -/
theorem replay_append (left right : List (Instruction n)) :
    ∀ {prior middle final : List (Formula n)},
      replay prior left = some middle → replay middle right = some final →
      replay prior (left ++ right) = some final := by
  induction left with
  | nil =>
    intro prior middle final hleft hright
    have heq : prior = middle := by simpa only [replay, Option.some.injEq] using hleft
    subst middle
    exact hright
  | cons r rest ih =>
    intro prior middle final hleft hright
    obtain ⟨premises, a, hexpand, hready, hrest⟩ := replay_cons_inv hleft
    rw [List.cons_append, replay_cons_of hexpand hready]
    exact ih hrest hright

/-- Replay only adds lines; all previously available conclusions remain available. -/
theorem replay_preserves (proof : List (Instruction n)) :
    ∀ {prior final : List (Formula n)}, replay prior proof = some final →
      ∀ a ∈ prior, a ∈ final := by
  induction proof with
  | nil =>
    intro prior final h a ha
    have heq : prior = final := by simpa only [replay, Option.some.injEq] using h
    subst final
    exact ha
  | cons r rest ih =>
    intro prior final h b hb
    obtain ⟨premises, a, hexpand, hready, hrest⟩ := replay_cons_inv h
    exact ih hrest b (List.mem_cons_of_mem a hb)

/-- Each line produced by replay has an independent proof tree when the prior
lines have proof trees. This is syntactic soundness, not semantic validity. -/
theorem replay_sound (proof : List (Instruction n)) :
    ∀ {prior final : List (Formula n)},
      (∀ a ∈ prior, Provable a) → replay prior proof = some final →
      ∀ a ∈ final, Provable a := by
  induction proof with
  | nil =>
    intro prior final hprior h
    have heq : prior = final := by simpa only [replay, Option.some.injEq] using h
    subst final
    exact hprior
  | cons r rest ih =>
    intro prior final hprior h
    obtain ⟨premises, a, hexpand, hready, hrest⟩ := replay_cons_inv h
    have ha : Provable a :=
      Provable.infer r premises a hexpand (fun b hb => hprior b (hready b hb))
    apply ih (prior := a :: prior) (final := final) ?_ hrest
    intro b hb
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      exact ha
    · exact hprior b hb

/-- Realize finitely many required formulas in a shared replay context.
The supplied scripts may work from any prior list. No selection of infinitely
many proofs, or enumeration of all possible instructions, is needed. -/
theorem replay_collect (targets : List (Formula n)) :
    (∀ a ∈ targets, ∀ prior : List (Formula n),
      ∃ proof : List (Instruction n), ∃ tail : List (Formula n),
        replay prior proof = some (a :: tail)) →
    ∀ prior : List (Formula n),
      ∃ proof : List (Instruction n), ∃ final : List (Formula n),
        replay prior proof = some final ∧ (∀ a ∈ targets, a ∈ final) := by
  induction targets with
  | nil =>
    intro _ prior
    refine ⟨[], prior, rfl, ?_⟩
    intro a ha
    cases ha
  | cons a targets ih =>
    intro hs prior
    obtain ⟨first, tail, hfirst⟩ := hs a (by simp) prior
    obtain ⟨rest, final, hrest, htargets⟩ :=
      ih (fun b hb => hs b (List.mem_cons_of_mem a hb)) (a :: tail)
    refine ⟨first ++ rest, final, replay_append first rest hfirst hrest, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      exact replay_preserves rest hrest a (by simp)
    · exact htargets b hb

/-- Linearize a finite proof tree, even when replay starts with extra lines. -/
theorem provable_replay {a : Formula n} (h : Provable a) :
    ∀ prior : List (Formula n),
      ∃ proof : List (Instruction n), ∃ tail : List (Formula n),
        replay prior proof = some (a :: tail) := by
  induction h with
  | infer r premises a hexpand earlier ih =>
    intro prior
    obtain ⟨lines, final, hlines, hready⟩ := replay_collect premises ih prior
    refine ⟨lines ++ [r], final, ?_⟩
    apply replay_append lines [r] hlines
    rw [replay_cons_of hexpand hready]
    rfl

/-- Every accepted proof script yields a proof tree for its last formula. -/
theorem check_sound {proof : List (Instruction n)} {a : Formula n}
    (hcheck : check proof a = true) : Provable a := by
  cases hrun : replay [] proof with
  | none => simp [check, hrun] at hcheck
  | some final =>
    cases final with
    | nil => simp [check, hrun] at hcheck
    | cons b tail =>
      have heq : b = a := by simpa [check, hrun] using hcheck
      subst b
      exact replay_sound proof (fun c hc => by cases hc) hrun a (by simp)

/-- Every proof tree admits a finite script accepted by the checker. -/
theorem check_complete {a : Formula n} (h : Provable a) :
    ∃ proof : List (Instruction n), check proof a = true := by
  obtain ⟨proof, tail, hrun⟩ := provable_replay h []
  exact ⟨proof, by simp [check, hrun]⟩

/-- The first equivalence requested in `MainClaim`, with no semantic hypotheses. -/
theorem checker_correct (a : Formula n) :
    Provable a ↔ ∃ proof : List (Instruction n), check proof a = true := by
  constructor
  · exact check_complete
  · rintro ⟨proof, hproof⟩
    exact check_sound hproof

/-- With checker correctness discharged, only the two semantic obligations remain. -/
theorem mainClaim_of_sound_complete
    (sound : ∀ {n}, 0 < n → ∀ a : Formula n, Provable a → Valid.{u} a)
    (completeFinite : ∀ {n}, 0 < n → ∀ a : Formula n, FiniteValid.{u} a → Provable a) :
    MainClaim.{u} :=
  mainClaim_of_parts checker_correct sound completeFinite

end ATLstar
