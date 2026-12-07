import ATLstarPast.Calculus

/-! Truth-table completeness for the actual propositional templates, with
arbitrary path formulas as the images of the propositional letters. -/
namespace ATLstarPast
open Expr
variable {n : Nat}

namespace Calculus

def pathImage (images : List (Formula n)) (index : Nat) : Formula n :=
  images[index]?.getD bot

def noStateHoles (_ : Nat) : Formula.State n := ⟨bot, rfl⟩

theorem inferPropositional (index : Fin (propositionalRules n).length)
    (images : List (Formula n))
    (premises : ∀ p ∈ (propositionalRules n)[index.val].premises,
      Proves (Template.instantiate noStateHoles (pathImage images) p)) :
    Proves (Template.instantiate noStateHoles (pathImage images)
      (propositionalRules n)[index.val].conclusion) := by
  apply Derivable.infer _ _ _ _ premises
  have member : (propositionalRules n)[index.val] ∈ propositionalRules n := List.getElem_mem index.isLt
  simp [rules, member]

end Calculus

namespace Proves
open Calculus

theorem mp {a b : Formula n} (ha : Proves a) (hab : Proves (imp a b)) :
    Proves b := by
  apply inferPropositional (n := n) ⟨7, by simp [propositionalRules]⟩ [a, b]
  intro f hf
  change f ∈ [Expr.atom (Hole.path 0),
    imp (Expr.atom (Hole.path 0)) (Expr.atom (Hole.path 1))] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ha
  · exact hab

end Proves

namespace Propositional
open Calculus

inductive Axiom : Formula n → Prop where
  | weaken (a b) : Axiom (imp a (imp b a))
  | distribute (a b c) : Axiom (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  | classical (a b) : Axiom (imp (imp (neg b) (neg a)) (imp a b))
  | left (a b) : Axiom (imp (conj a b) a)
  | right (a b) : Axiom (imp (conj a b) b)
  | both (a b) : Axiom (imp a (imp b (conj a b)))
  | truth : Axiom (top : Formula n)

theorem Axiom.proves {f : Formula n} (h : Axiom f) : Proves f := by
  cases h with
  | weaken a b => exact inferPropositional ⟨0, by simp [propositionalRules]⟩ [a, b] (by simp [propositionalRules, zeroPremise])
  | distribute a b c => exact inferPropositional ⟨1, by simp [propositionalRules]⟩ [a, b, c] (by simp [propositionalRules, zeroPremise])
  | classical a b => exact inferPropositional ⟨2, by simp [propositionalRules]⟩ [a, b] (by simp [propositionalRules, zeroPremise])
  | left a b => exact inferPropositional ⟨3, by simp [propositionalRules]⟩ [a, b] (by simp [propositionalRules, zeroPremise])
  | right a b => exact inferPropositional ⟨4, by simp [propositionalRules]⟩ [a, b] (by simp [propositionalRules, zeroPremise])
  | both a b => exact inferPropositional ⟨5, by simp [propositionalRules]⟩ [a, b] (by simp [propositionalRules, zeroPremise])
  | truth => exact inferPropositional ⟨6, by simp [propositionalRules]⟩ [] (by simp [propositionalRules, zeroPremise])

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

theorem Derives.assume {Γ : List (Formula n)} {a b} (h : Derives Γ a) :
    Derives (b :: Γ) a :=
  h.weaken (fun _ => List.mem_cons_of_mem _)

theorem Derives.head {Γ : List (Formula n)} (a : Formula n) :
    Derives (a :: Γ) a := .hyp List.mem_cons_self

theorem Derives.deduct {Γ : List (Formula n)} {a b} (h : Derives (a :: Γ) b) :
    Derives Γ (imp a b) := by
  induction h with
  | hyp mem =>
    rcases List.mem_cons.mp mem with rfl | mem
    · rename_i f
      exact .mp (.base (.weaken f f))
        (.mp (.base (.weaken f (imp f f))) (.base (.distribute f (imp f f) f)))
    · exact .mp (.hyp mem) (.base (.weaken _ _))
  | base ax => exact .mp (.base ax) (.base (.weaken _ _))
  | mp _ _ ih1 ih2 => exact .mp ih1 (.mp ih2 (.base (.distribute _ _ _)))

theorem Derives.explode {Γ : List (Formula n)} {a b} (h : Derives Γ a)
    (hn : Derives Γ (neg a)) : Derives Γ b :=
  h.mp ((hn.mp (.base (.weaken _ _))).mp (.base (.classical _ _)))

theorem Derives.reductio {Γ : List (Formula n)} {a}
    (h : Derives (neg a :: Γ) (neg top)) : Derives Γ a :=
  (.base .truth : Derives Γ top).mp (h.deduct.mp (.base (.classical _ _)))

theorem Derives.doubleNegElim {Γ : List (Formula n)} {a}
    (h : Derives Γ (neg (neg a))) : Derives Γ a :=
  reductio ((head (neg a)).explode h.assume)

theorem Derives.doubleNegIntro {Γ : List (Formula n)} {a}
    (h : Derives Γ a) : Derives Γ (neg (neg a)) := by
  apply reductio
  apply Derives.explode h.assume
  apply reductio
  exact (head (neg (neg a))).explode (head (neg (neg (neg a)))).assume

theorem Derives.byCases {Γ : List (Formula n)} {a b}
    (yes : Derives (a :: Γ) b) (no : Derives (neg a :: Γ) b) : Derives Γ b := by
  apply reductio
  have negative : Derives (neg b :: Γ) (neg a) := by
    apply reductio
    have positive : Derives (neg (neg a) :: neg b :: Γ) a := (head _).doubleNegElim
    exact (positive.mp yes.deduct.assume.assume).explode (head (neg b)).assume
  exact (negative.mp no.deduct.assume).explode (head (neg b))

theorem Derives.notBothLeft {Γ : List (Formula n)} {a b} (h : Derives Γ (neg a)) :
    Derives Γ (neg (conj a b)) := by
  apply reductio
  exact ((head (neg (neg (conj a b)))).doubleNegElim.mp (.base (.left a b))).explode h.assume

theorem Derives.notBothRight {Γ : List (Formula n)} {a b} (h : Derives Γ (neg b)) :
    Derives Γ (neg (conj a b)) := by
  apply reductio
  exact ((head (neg (neg (conj a b)))).doubleNegElim.mp (.base (.right a b))).explode h.assume

theorem Derives.toProves {Γ : List (Formula n)} {a} (h : Derives Γ a)
    (closed : ∀ b ∈ Γ, Proves b) : Proves a := by
  induction h with
  | hyp hx => exact closed _ hx
  | base ax => exact ax.proves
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
  | falsum => exact .base .truth
  | negation f ih =>
    have h := ih lits
    cases he : f.eval v <;> simp [eval, instantiate, signed, he] at h ⊢
    · exact h
    · exact h.doubleNegIntro
  | both f g ihf ihg =>
    have hf := ihf (fun p hp => lits p (List.mem_append_left _ hp))
    have hg := ihg (fun p hp => lits p (List.mem_append_right _ hp))
    cases ef : f.eval v <;> cases eg : g.eval v <;>
      simp [eval, instantiate, signed, ef, eg] at hf hg ⊢
    · exact hf.notBothLeft
    · exact hf.notBothLeft
    · exact hg.notBothRight
    · exact .mp hg (.mp hf (.base (.both _ _)))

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
      exact Derives.byCases (branch true) (branch false)
  exact combine f.vars [] (fun _ => false) (fun _ hp => Or.inl hp)

theorem provable_of_tautology (f : Skeleton) (taut : ∀ v, f.eval v = true)
    (image : Nat → Formula n) : Proves (f.instantiate image) :=
  (f.tautology taut image).toProves (by simp)

end Skeleton
end Propositional
end ATLstarPast



