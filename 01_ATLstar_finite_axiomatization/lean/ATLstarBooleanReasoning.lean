import ATLstarPureCalculus

/-! Finite propositional reasoning inside the object calculus. Each maximal
non-Boolean subformula is represented by a letter of the finite Hilbert basis. -/
namespace ATLstar.BooleanReasoning
open Formula Propositional Linear
variable {n : Nat}

def eval (v : Formula n → Prop) : Formula n → Prop
  | .bot => False
  | .neg a => ¬ eval v a
  | .conj a b => eval v a ∧ eval v b
  | a => v a

@[simp] theorem eval_neg (v) (a : Formula n) : eval v (neg a) ↔ ¬ eval v a := Iff.rfl
@[simp] theorem eval_conj (v) (a b : Formula n) : eval v (conj a b) ↔ eval v a ∧ eval v b := Iff.rfl
@[simp] theorem eval_imp (v) (a b : Formula n) : eval v (imp a b) ↔ (eval v a → eval v b) := by
  classical
  change (¬ (eval v a ∧ ¬ eval v b)) ↔ _
  grind
@[simp] theorem eval_disj (v) (a b : Formula n) : eval v (disj a b) ↔ eval v a ∨ eval v b := by
  classical
  change (¬ (¬ eval v a ∧ ¬ eval v b)) ↔ _
  grind
@[simp] theorem eval_iffF (v) (a b : Formula n) : eval v (iffF a b) ↔ (eval v a ↔ eval v b) := by
  simp only [iffF,eval_conj,eval_imp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
@[simp] theorem eval_top (v : Formula n → Prop) : eval v top := fun h => h.elim
@[simp] theorem eval_bot (v : Formula n → Prop) : ¬ eval v bot := fun h => h

private def leaves : Formula n → List (Formula n)
  | .bot => []
  | .neg a => leaves a
  | .conj a b => leaves a ++ leaves b
  | a => [a]

private def encode (table : List (Formula n)) : Formula n → Skeleton
  | .bot => .falsum
  | .neg a => .negation (encode table a)
  | .conj a b => .both (encode table a) (encode table b)
  | a => .letter (table.idxOf a)

private def entry (table : List (Formula n)) (j : Nat) : Formula n :=
  if hj : j < table.length then table[j] else bot

private theorem lookup {table : List (Formula n)} {a : Formula n} (h : a ∈ table) :
    entry table (table.idxOf a) = a := by simp [entry,List.idxOf_lt_length_iff.mpr h,List.getElem_idxOf]

private theorem instantiate_encode (table : List (Formula n)) (a : Formula n)
    (cover : ∀ f ∈ leaves a, f ∈ table) : (encode table a).instantiate (entry table) = a := by
  induction a with
  | bot => rfl
  | atom p => exact lookup (cover _ (by simp [leaves]))
  | nextTime f ih => exact lookup (cover _ (by simp [leaves]))
  | untilF f g ih jh => exact lookup (cover _ (by simp [leaves]))
  | can c f ih => exact lookup (cover _ (by simp [leaves]))
  | neg f ih => exact congrArg neg (ih cover)
  | conj f g ih jh =>
    change conj ((encode table f).instantiate _) ((encode table g).instantiate _) = _
    rw [ih (fun z hz => cover _ (List.mem_append_left _ hz)),
      jh (fun z hz => cover _ (List.mem_append_right _ hz))]

private theorem eval_encode (table : List (Formula n)) (v : Nat → Bool) (a : Formula n) :
    (encode table a).eval v = true ↔ eval (fun f => v (table.idxOf f) = true) a := by
  induction a with
  | bot => simp [encode,Skeleton.eval,eval]
  | atom | can | nextTime | untilF => rfl
  | neg f ih =>
    change (!(encode table f).eval v) = true ↔ ¬ eval _ f
    rw [← ih]
    cases (encode table f).eval v <;> decide
  | conj f g ih jh => exact Bool.and_eq_true_iff.trans (and_congr ih jh)

theorem tautology (a : Formula n) (valid : ∀ v, eval v a) : Proven a := by
  let table := leaves a
  have proof := (encode table a).tautology
    (fun v => (eval_encode table v a).mpr (valid _)) (entry table)
  exact (instantiate_encode table a (fun _ h => h)) ▸ fromDerives proof (by simp)

/-- Boolean tautologies with arbitrary strategic subformulas as leaves. -/
theorem object_tautology (a : Formula n) (valid : ∀ v, eval v a) : Provable a := by
  let table := leaves a
  have proof := (encode table a).provable_of_tautology
    (fun v => (eval_encode table v a).mpr (valid _)) (entry table)
  exact (instantiate_encode table a (fun _ h => h)) ▸ proof

theorem consequence (premises : List (Formula n)) (a : Formula n)
    (proven : ∀ b ∈ premises, Proven b)
    (follows : ∀ v, (∀ b ∈ premises, eval v b) → eval v a) : Proven a := by
  induction premises generalizing a with
  | nil => exact tautology a (fun v => follows v (by simp))
  | cons p ps ih =>
    apply (proven p (by simp)).mp
    apply ih (imp p a) (fun f hf => proven f (List.mem_cons_of_mem p hf))
    intro v env
    exact (eval_imp v p a).mpr (fun hp => follows v (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | h
      · exact hp
      · exact env f h))

theorem fromOne {a b : Formula n} (ha : Proven a)
    (h : ∀ v, eval v a → eval v b) : Proven b :=
  consequence [a] b (by simpa using ha) (fun v env => h v (env _ (by simp)))

theorem fromTwo {a b c : Formula n} (ha : Proven a) (hb : Proven b)
    (h : ∀ v, eval v a → eval v b → eval v c) : Proven c := by
  apply consequence [a,b] c
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · have eq : f=b := by simpa using hf
      exact eq ▸ hb
  · exact fun v env => h v (env _ (by simp)) (env _ (by simp))

@[simp] theorem eval_orList (v) (fs : List (Formula n)) :
    eval v (orList fs) ↔ ∃ f ∈ fs, eval v f := by
  induction fs with
  | nil => simp [orList]
  | cons a fs ih =>
    cases fs with
    | nil => simp [orList]
    | cons b bs =>
      change eval v (disj a (orList (b::bs))) ↔ _
      rw [eval_disj,ih]
      simp [List.mem_cons,or_and_right,exists_or]

end ATLstar.BooleanReasoning
