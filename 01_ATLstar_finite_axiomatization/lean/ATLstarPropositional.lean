import ATLstarChecker

/-! Appendix. A truth-table tautology has a finite Hilbert derivation even
when its placeholders stand for arbitrary ATL* path formulas. -/
namespace ATLstar
open Formula
variable {n : Nat}

theorem Provable.base {f : Formula n} (tag : AxiomTag) (a b d : Formula n)
    (c e : Coalition n) (ok : axiomInstance tag a b d c e = some f) : Provable f :=
  .infer (.base tag a b d c e) [] f (by simp [expand, ok]) (by simp)

theorem Provable.mp {a b : Formula n} (ha : Provable a) (hab : Provable (imp a b)) :
    Provable b := by
  apply Provable.infer (.mp a b) [a, imp a b] b rfl
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ha
  · exact hab

namespace Propositional

inductive Axiom : Formula n → Prop where
  | p1 (a b) : Axiom (imp a (imp b a))
  | p2 (a b d) : Axiom (imp (imp a (imp b d)) (imp (imp a b) (imp a d)))
  | p3 (a d) : Axiom (imp (imp a d) (imp (imp (neg a) d) d))
  | p4 : Axiom (top : Formula n)
  | p5 (a) : Axiom (imp a (neg (neg a)))
  | p6 (a b) : Axiom (imp a (imp b (conj a b)))
  | p7 (a b) : Axiom (imp (neg a) (neg (conj a b)))
  | p8 (a b) : Axiom (imp (neg b) (neg (conj a b)))

theorem Axiom.provable {f : Formula n} (h : Axiom f) : Provable f := by
  cases h with
  | p1 a b => exact .base .p1 a b bot 0 0 rfl
  | p2 a b d => exact .base .p2 a b d 0 0 rfl
  | p3 a d => exact .base .p3 a bot d 0 0 rfl
  | p4 => exact .base .p4 bot bot bot 0 0 rfl
  | p5 a => exact .base .p5 a bot bot 0 0 rfl
  | p6 a b => exact .base .p6 a b bot 0 0 rfl
  | p7 a b => exact .base .p7 a b bot 0 0 rfl
  | p8 a b => exact .base .p8 a b bot 0 0 rfl

inductive Derives (Γ : List (Formula n)) : Formula n → Prop where
  | hyp {a} : a ∈ Γ → Derives Γ a
  | base {a} : Axiom a → Derives Γ a
  | mp {a b} : Derives Γ a → Derives Γ (imp a b) → Derives Γ b

theorem Derives.weaken {Γ Δ : List (Formula n)} {a} (h : Derives Γ a)
    (incl : ∀ f ∈ Γ, f ∈ Δ) : Derives Δ a := by
  induction h with
  | hyp mem => exact .hyp (incl _ mem)
  | base ax => exact .base ax
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

theorem Derives.deduct {Γ : List (Formula n)} {a b} (h : Derives (a :: Γ) b) :
    Derives Γ (imp a b) := by
  induction h with
  | hyp mem =>
    rcases List.mem_cons.mp mem with rfl | mem
    · rename_i f
      exact .mp (.base (.p1 f f)) (.mp (.base (.p1 f (imp f f))) (.base (.p2 f (imp f f) f)))
    · exact .mp (.hyp mem) (.base (.p1 _ _))
  | base ax => exact .mp (.base ax) (.base (.p1 _ _))
  | mp _ _ ih1 ih2 => exact .mp ih1 (.mp ih2 (.base (.p2 _ _ _)))

theorem Derives.toProvable {Γ : List (Formula n)} {a} (h : Derives Γ a)
    (closed : ∀ b ∈ Γ, Provable b) : Provable a := by
  induction h with
  | hyp hx => exact closed _ hx
  | base ax => exact ax.provable
  | mp _ _ ih1 ih2 => exact ih1.mp ih2

inductive Skeleton where
  | letter (p : Nat)
  | falsum
  | negation (f : Skeleton)
  | both (f g : Skeleton)

namespace Skeleton
def eval (v : Nat → Bool) : Skeleton → Bool
  | .letter p => v p
  | .falsum => false
  | .negation f => !(f.eval v)
  | .both f g => f.eval v && g.eval v

def instantiate (image : Nat → Formula n) : Skeleton → Formula n
  | .letter p => image p
  | .falsum => bot
  | .negation f => neg (f.instantiate image)
  | .both f g => conj (f.instantiate image) (g.instantiate image)

def vars : Skeleton → List Nat
  | .letter p => [p]
  | .falsum => []
  | .negation f => f.vars
  | .both f g => f.vars ++ g.vars

def signed (v : Bool) (f : Formula n) := if v then f else neg f

/-- For one row of the truth table, derive the signed value of every subformula. -/
theorem row (f : Skeleton) (v : Nat → Bool) (image : Nat → Formula n) (Γ : List (Formula n))
    (lits : ∀ p ∈ f.vars, Derives Γ (signed (v p) (image p))) :
    Derives Γ (signed (f.eval v) (f.instantiate image)) := by
  induction f with
  | letter p => exact lits p (by simp [vars])
  | falsum => exact .base .p4
  | negation f ih =>
    have h := ih lits
    cases he : f.eval v <;> simp [eval, instantiate, signed, he] at h ⊢
    · exact h
    · exact .mp h (.base (.p5 _))
  | both f g ihf ihg =>
    have hf := ihf (fun p hp => lits p (List.mem_append_left _ hp))
    have hg := ihg (fun p hp => lits p (List.mem_append_right _ hp))
    cases ef : f.eval v <;> cases eg : g.eval v <;>
      simp [eval, instantiate, signed, ef, eg] at hf hg ⊢
    · exact .mp hf (.base (.p7 _ _))
    · exact .mp hf (.base (.p7 _ _))
    · exact .mp hg (.base (.p8 _ _))
    · exact .mp hg (.mp hf (.base (.p6 _ _)))

/-- Eliminate each variable by P3 after discharging the two possible literals. -/
theorem tautology (f : Skeleton) (taut : ∀ v, f.eval v = true) (image : Nat → Formula n) :
    Derives [] (f.instantiate image) := by
  have combine (todo : List Nat) (Γ : List (Formula n)) (v : Nat → Bool)
      (covered : ∀ p ∈ f.vars, p ∈ todo ∨ Derives Γ (signed (v p) (image p))) :
      Derives Γ (f.instantiate image) := by
    induction todo generalizing Γ v with
    | nil =>
      simpa [taut, signed] using f.row v image Γ (fun p hp => (covered p hp).resolve_left (by simp))
    | cons x xs ih =>
      have branch (b : Bool) : Derives (signed b (image x) :: Γ) (f.instantiate image) := by
        apply ih _ (fun p => if p = x then b else v p)
        intro p hp
        by_cases eq : p = x
        · subst p
          exact Or.inr (by simp only [ite_true]; exact .hyp (List.mem_cons_self))
        · rcases covered p hp with mem | der
          · exact Or.inl ((List.mem_cons.mp mem).resolve_left eq)
          · simp only [eq, ite_false]
            exact Or.inr (der.weaken (fun _ hm => List.mem_cons_of_mem _ hm))
      exact .mp (branch false).deduct (.mp (branch true).deduct (.base (.p3 _ _)))
  exact combine f.vars [] (fun _ => false) (fun _ hp => Or.inl hp)

theorem provable_of_tautology (f : Skeleton) (taut : ∀ v, f.eval v = true)
    (image : Nat → Formula n) : Provable (f.instantiate image) :=
  (f.tautology taut image).toProvable (by simp)

end Skeleton
end Propositional
end ATLstar
