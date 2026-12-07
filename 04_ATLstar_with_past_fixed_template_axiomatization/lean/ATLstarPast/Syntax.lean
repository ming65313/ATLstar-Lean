import Std

/-! Syntax shared by object formulas and the fixed rule templates. -/
namespace ATLstarPast

abbrev Coalition (n : Nat) := BitVec n

inductive Expr (n : Nat) (Atom : Type) where
  | atom (p : Atom)
  | bot
  | neg (a : Expr n Atom)
  | conj (a b : Expr n Atom)
  | nextTime (a : Expr n Atom)
  | untilF (a b : Expr n Atom)
  | previous (a : Expr n Atom)
  | since (a b : Expr n Atom)
  | can (c : Coalition n) (a : Expr n Atom)
  deriving DecidableEq, Repr

abbrev Formula (n : Nat) := Expr n Nat

namespace Expr

variable {n : Nat} {Atom Other : Type}

def top : Expr n Atom := neg bot
def disj (a b : Expr n Atom) : Expr n Atom := neg (conj (neg a) (neg b))
def imp (a b : Expr n Atom) : Expr n Atom := neg (conj a (neg b))
def iffF (a b : Expr n Atom) : Expr n Atom := conj (imp a b) (imp b a)
def eventually (a : Expr n Atom) : Expr n Atom := untilF top a
def always (a : Expr n Atom) : Expr n Atom := neg (eventually (neg a))
def historically (a : Expr n Atom) : Expr n Atom := neg (since top (neg a))
def allPaths (a : Expr n Atom) : Expr n Atom := can 0 a
def somePath (a : Expr n Atom) : Expr n Atom := neg (allPaths (neg a))
def dual (c : Coalition n) (a : Expr n Atom) : Expr n Atom := neg (can c (neg a))

/-- Every expression is a path expression. The argument records which atoms
    should also count as state expressions. -/
def isState (stateAtom : Atom → Bool) : Expr n Atom → Bool
  | .atom p => stateAtom p
  | .bot | .can _ _ => true
  | .neg a => isState stateAtom a
  | .conj a b => isState stateAtom a && isState stateAtom b
  | .nextTime _ | .untilF _ _ | .previous _ | .since _ _ => false

/-- Simultaneous substitution does not recurse into an inserted expression. -/
def subst (image : Atom → Expr n Other) : Expr n Atom → Expr n Other
  | .atom p => image p
  | .bot => .bot
  | .neg a => .neg (subst image a)
  | .conj a b => .conj (subst image a) (subst image b)
  | .nextTime a => .nextTime (subst image a)
  | .untilF a b => .untilF (subst image a) (subst image b)
  | .previous a => .previous (subst image a)
  | .since a b => .since (subst image a) (subst image b)
  | .can c a => .can c (subst image a)

@[simp] theorem subst_top (image : Atom → Expr n Other) :
    subst image (top : Expr n Atom) = top := rfl

@[simp] theorem subst_imp (image : Atom → Expr n Other) (a b : Expr n Atom) :
    subst image (imp a b) = imp (subst image a) (subst image b) := rfl

@[simp] theorem subst_disj (image : Atom → Expr n Other) (a b : Expr n Atom) :
    subst image (disj a b) = disj (subst image a) (subst image b) := rfl

@[simp] theorem subst_iffF (image : Atom → Expr n Other) (a b : Expr n Atom) :
    subst image (iffF a b) = iffF (subst image a) (subst image b) := rfl

@[simp] theorem subst_eventually (image : Atom → Expr n Other) (a : Expr n Atom) :
    subst image (eventually a) = eventually (subst image a) := rfl

@[simp] theorem subst_always (image : Atom → Expr n Other) (a : Expr n Atom) :
    subst image (always a) = always (subst image a) := rfl

@[simp] theorem subst_historically (image : Atom → Expr n Other) (a : Expr n Atom) :
    subst image (historically a) = historically (subst image a) := rfl

@[simp] theorem subst_allPaths (image : Atom → Expr n Other) (a : Expr n Atom) :
    subst image (allPaths a) = allPaths (subst image a) := rfl

@[simp] theorem subst_somePath (image : Atom → Expr n Other) (a : Expr n Atom) :
    subst image (somePath a) = somePath (subst image a) := rfl

@[simp] theorem subst_dual (image : Atom → Expr n Other) (C : Coalition n) (a : Expr n Atom) :
    subst image (dual C a) = dual C (subst image a) := rfl

@[simp] theorem subst_atom_id (f : Expr n Atom) : subst atom f = f := by
  induction f <;> simp_all [subst]

theorem subst_comp (image : Atom → Expr n Other) {Third : Type}
    (nextImage : Other → Expr n Third) (f : Expr n Atom) :
    subst nextImage (subst image f) = subst (fun p => subst nextImage (image p)) f := by
  induction f <;> simp_all [subst]

theorem isState_subst (stateAtom : Atom → Bool) (otherStateAtom : Other → Bool)
    (image : Atom → Expr n Other)
    (himage : ∀ p, stateAtom p = true → isState otherStateAtom (image p) = true)
    (f : Expr n Atom) (hf : isState stateAtom f = true) :
    isState otherStateAtom (subst image f) = true := by
  induction f <;> simp_all [isState, subst, Bool.and_eq_true]

def hasPast : Expr n Atom → Bool
  | .previous _ | .since _ _ => true
  | .atom _ | .bot => false
  | .neg a | .nextTime a | .can _ a => hasPast a
  | .conj a b | .untilF a b => hasPast a || hasPast b

end Expr

namespace Formula

variable {n : Nat}

def isState : Formula n → Bool := Expr.isState (fun _ => true)
abbrev State (n : Nat) := {a : Formula n // isState a = true}

theorem isState_subst (image : Nat → Formula n)
    (himage : ∀ p, isState (image p) = true) (f : Formula n)
    (hf : isState f = true) : isState (Expr.subst image f) = true :=
  Expr.isState_subst _ _ image (fun p _ => himage p) f hf

end Formula

inductive Hole where
  | state (index : Nat)
  | path (index : Nat)
  deriving DecidableEq, Repr

abbrev Template (n : Nat) := Expr n Hole

namespace Template

variable {n : Nat}

def instantiate (state : Nat → Formula.State n) (path : Nat → Formula n) :
    Template n → Formula n :=
  Expr.subst fun
    | .state i => (state i).val
    | .path i => path i

theorem instantiate_isState (state : Nat → Formula.State n) (path : Nat → Formula n)
    (t : Template n)
    (ht : t.isState (fun h => match h with | .state _ => true | .path _ => false) = true) :
    Formula.isState (instantiate state path t) = true := by
  apply Expr.isState_subst _ _ _ _ t ht
  intro p hp
  cases p with
  | state i => exact (state i).property
  | path i => cases hp

end Template
end ATLstarPast


