import ATLstarLTL
import ATLstarPropositional

/-! The subsystem L of section c2, internalized on the pure LTL datatype.
Only P1–P8, T1–T8, MP and G-necessitation can occur in its proof trees. -/
namespace ATLstar.Linear
open Formula
variable {n : Nat}

namespace Connective
def imp (a b : LTL) := LTL.neg (.conj a (.neg b))
def disj (a b : LTL) := LTL.neg (.conj (.neg a) (.neg b))
def iffF (a b : LTL) := LTL.conj (imp a b) (imp b a)
def top := LTL.neg .bot
def eventually (a : LTL) := LTL.untilF top a
def always (a : LTL) := LTL.neg (eventually (.neg a))
end Connective

inductive Scheme
  | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8
  | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8
  deriving DecidableEq

def Scheme.statement (tag : Scheme) (a b c : LTL) : LTL :=
  let arr := Connective.imp
  let eqv := Connective.iffF
  let g := Connective.always
  let x := LTL.nextTime
  match tag with
  | .p1 => arr a (arr b a)
  | .p2 => arr (arr a (arr b c)) (arr (arr a b) (arr a c))
  | .p3 => arr (arr a c) (arr (arr (.neg a) c) c)
  | .p4 => Connective.top
  | .p5 => arr a (.neg (.neg a))
  | .p6 => arr a (arr b (.conj a b))
  | .p7 => arr (.neg a) (.neg (.conj a b))
  | .p8 => arr (.neg b) (.neg (.conj a b))
  | .t1 => eqv (Connective.eventually (.neg (.neg a))) (Connective.eventually a)
  | .t2 => eqv (x (.neg a)) (.neg (x a))
  | .t3 => arr (x (arr a b)) (arr (x a) (x b))
  | .t4 => arr (g (arr a b)) (arr (g a) (g b))
  | .t5 => arr (g a) (.conj a (.conj (x a) (x (g a))))
  | .t6 => arr (g (arr a (x a))) (arr a (g a))
  | .t7 => eqv (.untilF a b) (Connective.disj b (.conj a (x (.untilF a b))))
  | .t8 => arr (.untilF a b) (Connective.eventually b)

def Scheme.tag : Scheme → AxiomTag
  | .p1 => .p1 | .p2 => .p2 | .p3 => .p3 | .p4 => .p4
  | .p5 => .p5 | .p6 => .p6 | .p7 => .p7 | .p8 => .p8
  | .t1 => .t1 | .t2 => .t2 | .t3 => .t3 | .t4 => .t4
  | .t5 => .t5 | .t6 => .t6 | .t7 => .t7 | .t8 => .t8

theorem Scheme.expands (s : Scheme) (n : Nat) (a b c : LTL) :
    axiomInstance s.tag (a.embed (n:=n)) b.embed c.embed 0 0 = some (s.statement a b c).embed := by
  cases s <;> rfl

inductive Hilbert : LTL → Prop
  | base (s : Scheme) (a b c : LTL) : Hilbert (s.statement a b c)
  | mp {a b} : Hilbert a → Hilbert (Connective.imp a b) → Hilbert b
  | necG {a} : Hilbert a → Hilbert (Connective.always a)

theorem Hilbert.toProvable {a : LTL} (h : Hilbert a) (n : Nat) : Provable (a.embed (n:=n)) := by
  induction h with
  | base s a b c => exact .base s.tag a.embed b.embed c.embed 0 0 (s.expands n a b c)
  | mp _ _ ih jh => exact ih.mp jh
  | @necG a _ ih => exact .infer (.necG a.embed) [a.embed] _ rfl (by simpa using ih)

/-- Signed descriptions use the ambient formula datatype as notation. Erasure
commutes with Boolean and temporal operations, and is the identity on LTL. -/
def erase : Formula n → LTL
  | .atom p => .atom p
  | .bot | .can .. => .bot
  | .neg a => .neg (erase a)
  | .conj a b => .conj (erase a) (erase b)
  | .nextTime a => .nextTime (erase a)
  | .untilF a b => .untilF (erase a) (erase b)

@[simp] theorem erase_embed (n : Nat) (f : LTL) : erase (f.embed (n:=n))=f := by
  induction f <;> simp [erase,LTL.embed, *]

abbrev Proven (f : Formula n) := Hilbert (erase f)
def Compatible (f : Formula n) := ¬ Proven (neg f)

theorem fromProp {a : Formula n} (h : Propositional.Axiom a) : Proven a := by
  cases h with
  | p1 a b => exact .base .p1 (erase a) (erase b) .bot
  | p2 a b c => exact .base .p2 (erase a) (erase b) (erase c)
  | p3 a c => exact .base .p3 (erase a) .bot (erase c)
  | p4 => exact .base .p4 .bot .bot .bot
  | p5 a => exact .base .p5 (erase a) .bot .bot
  | p6 a b => exact .base .p6 (erase a) (erase b) .bot
  | p7 a b => exact .base .p7 (erase a) (erase b) .bot
  | p8 a b => exact .base .p8 (erase a) (erase b) .bot

theorem fromDerives {Γ : List (Formula n)} {a : Formula n} (h : Propositional.Derives Γ a)
    (env : ∀ f ∈ Γ, Proven f) : Proven a := by
  induction h with
  | hyp mem => exact env _ mem
  | base ax => exact fromProp ax
  | mp _ _ ih jh => exact ih.mp jh

end ATLstar.Linear
