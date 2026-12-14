import ATLstarMain

namespace ATLstar.Opt
open Formula
variable {n m : Nat}

structure Request (n : Nat) where
  C : Coalition n
  pos : Bool
  goal : Formula n
  start : Formula n
  cont : Formula n

namespace Request
def active (r : Request n) := disj r.start r.cont
def signed (r : Request n) (a : Formula n) := if r.pos then a else neg a
def trigger (r : Request n) := r.signed (can r.C r.goal)
def obligation (r : Request n) :=
  imp (conj r.trigger (conj r.start (nextTime (always r.cont)))) (r.signed r.goal)

def conflict (r t : Request n) : Bool :=
  if r.pos then
    if t.pos then decide (∃ i : Fin n, r.C.getLsbD i.val = true ∧ t.C.getLsbD i.val = true)
    else decide (∃ i : Fin n, r.C.getLsbD i.val = true ∧ t.C.getLsbD i.val ≠ true)
  else !t.pos
end Request

abbrev Family (n m : Nat) := Fin m → Request n
def forbidden (R : Family n m) (i j : Fin m) :=
  (decide (i<j) || (R i).pos != (R j).pos) && (R i).conflict (R j)

theorem forbidden_ne {R : Family n m} {i j} (h : forbidden R i j=true) : i≠j := by
  rintro rfl
  simp [forbidden] at h

theorem orient {R : Family n m} {i j} (ne : i≠j) (bad : (R i).conflict (R j)=true) :
    forbidden R i j=true ∨ forbidden R j i=true := by
  by_cases e : (R i).pos=(R j).pos
  · by_cases lt : i<j
    · exact .inl (by simp [forbidden,lt,bad])
    · have lt' : j<i := by omega
      have rev : (R j).conflict (R i)=true := by
        cases b : (R j).pos
        · simp [Request.conflict,e,b]
        · simp [Request.conflict,e,b] at bad ⊢
          obtain ⟨a,x,y⟩ := bad
          exact ⟨a,y,x⟩
      exact .inr (by simp [forbidden,lt',rev])
  · exact .inl (by simp [forbidden,e,bad])

def comp (R : Family n m) :=
  let ids := List.finRange m
  andList ((ids.map fun i => neg (conj (R i).start (R i).cont)) ++
    ids.flatMap fun i => (ids.filter fun j => forbidden R i j).map
      fun j => neg (conj (R i).active (R j).active))
def body (R : Family n m) := andList ((List.finRange m).map fun i => (R i).obligation)
def formed (R : Family n m) :=
  (List.finRange m).all fun i => (R i).start.isState && (R i).cont.isState

def allowed : AxiomTag → Bool
  | .c1 | .c2 | .c3 | .c4 | .lc => false
  | _ => true

inductive Instruction (n : Nat) where
  | base (tag : AxiomTag) (a b d : Formula n)
  | grand (a : Formula n)
  | mp (a b : Formula n)
  | necG (a : Formula n)
  | necA (a : Formula n)
  | us (table : List (Nat × Formula n)) (a : Formula n)
  | memory (updates : List (Nat × Formula n)) (a : Formula n)
  | witness (m : Nat) (R : Family n m)

def expand : Instruction n → Option (Clause n)
  | .base tag a b d => if allowed tag then ATLstar.expand (.base tag a b d 0 0) else none
  | .grand a => some ([], iffF (can (~~~0) a) (somePath a))
  | .mp a b => ATLstar.expand (.mp a b)
  | .necG a => ATLstar.expand (.necG a)
  | .necA a => ATLstar.expand (.necA a)
  | .us table a => ATLstar.expand (.us table a)
  | .memory updates a => memoryClause updates a
  | .witness _ R => if formed R then some ([comp R], somePath (always (body R))) else none

/-- The finite proof-tree closure of the syntactic rules, independent of CGS semantics. -/
inductive Provable {n : Nat} : Formula n → Prop where
  | infer (r : Instruction n) (premises : List (Formula n)) (a : Formula n)
      (instanceOK : expand r = some (premises, a))
      (earlier : ∀ b ∈ premises, Provable b) : Provable a

/-- Replay a sequence of instructions. Previous conclusions are stored newest first;
looking up a matching earlier line avoids encoding explicit line numbers. -/
def replay {n} (prior : List (Formula n)) : List (Instruction n) → Option (List (Formula n))
  | [] => some prior
  | r :: rest => do
    let (premises, a) ← expand r
    guard (premises.all prior.contains)
    replay (a :: prior) rest

def check {n} (proof : List (Instruction n)) (a : Formula n) : Bool :=
  match replay [] proof with
  | some (last :: _) => last == a
  | _ => false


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


end ATLstar.Opt
