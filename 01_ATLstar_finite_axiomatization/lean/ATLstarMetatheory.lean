import ATLstarSplicing
import ATLstarMemory
import ATLstarPropositional

/-! Soundness at the actual rule expander, and the passage from finite state
countermodels to arbitrary path formulas in the last section of the manuscript. -/
namespace ATLstar
universe u
open Formula
variable {n : Nat}

theorem axiom_valid (tag : AxiomTag) (a b d : Formula n) (c e : Coalition n)
    {f : Formula n} (ok : axiomInstance tag a b d c e = some f) : Valid.{u} f := by
  cases tag
  all_goals first | exact elementary_axiom_valid _ a b d c e rfl ok | skip
  all_goals simp only [axiomInstance] at ok
  all_goals try (split at ok <;> rename_i side <;> try contradiction)
  all_goals simp only [Option.some.injEq] at ok
  all_goals subst f
  · exact valid_c1 c
  · exact valid_c2 c
  · simp only [Bool.and_eq_true, beq_iff_eq] at side
    exact valid_c3 c e side.1.1 side.1.2 side.2
  · exact valid_c4 side
  · exact valid_a1 a b
  · exact valid_a2 a
  · exact valid_a3 a
  · exact valid_a4 a
  · exact valid_a5 side
  · exact valid_a6 a
  · exact valid_lc (Bool.and_eq_true_iff.mp side).1 (Bool.and_eq_true_iff.mp side).2

def RuleSound (r : Instruction n) : Prop :=
  ∀ ps a, expand r = some (ps, a) → (∀ b ∈ ps, Valid.{u} b) → Valid.{u} a

def Instruction.isWitness : Instruction n → Bool
  | .witness .. => true
  | _ => false

/-- All 27 base schemata and the six non-witness rules preserve validity. -/
theorem ruleSound_without_witness (r : Instruction n) (ordinary : r.isWitness = false) :
    RuleSound.{u} r := by
  intro ps f ok earlier
  cases r with
  | base tag a b d c e =>
    cases eq : axiomInstance tag a b d c e with
    | none => simp [expand, eq] at ok
    | some g =>
      simp [expand, eq] at ok
      exact ok.2 ▸ axiom_valid tag a b d c e eq
  | mp a b =>
    simp [expand] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact valid_mp (earlier a (by simp)) (earlier (imp a b) (by simp))
  | necG a =>
    simp [expand] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact valid_necG (earlier a (by simp))
  | necA a =>
    simp [expand] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact valid_necA (earlier a (by simp))
  | monotone c a b =>
    simp only [expand] at ok
    split at ok <;> try contradiction
    simp at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact valid_monotone c (earlier _ (by simp))
  | us table a =>
    simp only [expand] at ok
    split at ok <;> try contradiction
    rename_i side
    simp at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact valid_us table (List.all_eq_true.mp (Bool.and_eq_true_iff.mp side).2) (earlier a (by simp))
  | memory updates a =>
    simp only [expand, memoryClause] at ok
    split at ok <;> try contradiction
    rename_i side
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at side
    simp at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact valid_memory updates side.1.1.1 side.1.1.2 side.1.2 side.2 (earlier _ (by simp))
  | witness w a => contradiction

/-- An accepted witness-free script is semantically valid, with no assumptions. -/
theorem checked_valid_without_witness {proof : List (Instruction n)} {a : Formula n}
    (ordinary : ∀ r ∈ proof, r.isWitness = false) (ok : check proof a = true) : Valid.{u} a := by
  have go (lines : List (Instruction n)) (safe : ∀ r ∈ lines, r.isWitness = false)
      {prior final : List (Formula n)} (hp : ∀ b ∈ prior, Valid.{u} b)
      (run : replay prior lines = some final) : ∀ b ∈ final, Valid.{u} b := by
    induction lines generalizing prior with
    | nil =>
      have eq : prior = final := Option.some.inj run
      exact eq ▸ hp
    | cons r rest ih =>
      obtain ⟨ps, f, ex, ready, tail⟩ := replay_cons_inv run
      have hf := ruleSound_without_witness r (safe r (by simp)) ps f ex
        (fun b hb => hp b (ready b hb))
      apply ih (fun x hx => safe x (List.mem_cons_of_mem _ hx)) _ tail
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact hf
      · exact hp b mem
  cases run : replay [] proof with
  | none => simp [check, run] at ok
  | some final =>
    cases final with
    | nil => simp [check, run] at ok
    | cons f fs =>
      have eq : f = a := by simpa [check, run] using ok
      exact eq ▸ go proof ordinary (by simp) run f (by simp)

theorem sound_of_witness (witness : ∀ (w : WitnessData n) a, RuleSound.{u} (.witness w a))
    {a : Formula n} (h : Provable a) : Valid.{u} a := by
  induction h with
  | infer r ps f ok _ ih =>
    have sound : RuleSound.{u} r := by
      cases r <;> first | exact witness _ _ | exact ruleSound_without_witness _ rfl
    exact sound ps f ok ih

theorem finiteValid_allPaths (a : Formula n) :
    FiniteValid.{u} (allPaths a) ↔ FiniteValid.{u} a := by
  constructor
  · intro h M fin w k
    exact (M.holds_imp _ _ w k).mp (valid_a2 a M w k) (h M fin w k)
  · intro h M fin w k
    exact (M.holds_allPaths _ w k).mpr (fun v _ => h M fin v 0)

/-- Consistency of a state formula is realized at a state of a finite CGS. -/
def FiniteStateRealization (n : Nat) : Prop :=
  ∀ a : Formula n, a.isState = true → ¬ Provable (neg a) →
    ∃ M : CGS.{u} n, M.IsFinite ∧ ∃ s, M.StateHolds a s

private theorem dne_provable (a : Formula n) : Provable (imp (neg (neg a)) a) := by
  let x := Propositional.Skeleton.letter 0
  let f := Propositional.Skeleton.negation (.both (.negation (.negation x)) (.negation x))
  exact f.provable_of_tautology (fun v => by cases h : v 0 <;> simp [f, x, Propositional.Skeleton.eval, h])
    (fun _ => a)

theorem completeFinite_of_state_realization (models : FiniteStateRealization.{u} n)
    (a : Formula n) (h : FiniteValid.{u} a) : Provable a := by
  have finiteA := (finiteValid_allPaths a).mpr h
  have derivA : Provable (allPaths a) := by
    apply Classical.byContradiction
    intro hnp
    have consistent : ¬ Provable (neg (neg (allPaths a))) :=
      fun hnn => hnp (hnn.mp (dne_provable _))
    obtain ⟨M, fin, s, hs⟩ := models (neg (allPaths a)) rfl consistent
    exact hs (finiteA M fin (M.fromState s) 0)
  exact derivA.mp (.base .a2 a bot bot 0 0 rfl)

/-- The remaining hypotheses are the witness rule and the finite realization theorem. -/
theorem mainClaim_of_witness_and_finite_realization
    (witness : ∀ n, 0 < n → ∀ (w : WitnessData n) a, RuleSound.{u} (.witness w a))
    (models : ∀ n, 0 < n → FiniteStateRealization.{u} n) : MainClaim.{u} :=
  mainClaim_of_sound_complete (fun hn _ => sound_of_witness (witness _ hn))
    (fun hn => completeFinite_of_state_realization (models _ hn))

end ATLstar
