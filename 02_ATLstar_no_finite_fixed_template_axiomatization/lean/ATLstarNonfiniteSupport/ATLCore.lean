import Std

/-! ATL* syntax and standard perfect-recall concurrent-game semantics. -/

namespace ATLstarNonfinite.ATL

universe u

abbrev Coalition (n : Nat) := BitVec n

/-- Every term is a path formula. State formulas form a syntactic subclass. -/
inductive Formula (n : Nat) where
  | atom (p : Nat)
  | bot
  | neg (a : Formula n)
  | conj (a b : Formula n)
  | can (c : Coalition n) (a : Formula n)
  | nextTime (a : Formula n)
  | untilF (a b : Formula n)
  deriving DecidableEq

namespace Formula
variable {n : Nat}
local notation "F" => Formula n
def top : F := neg bot
def disj (a b : F) : F := neg (conj (neg a) (neg b))
def imp (a b : F) : F := neg (conj a (neg b))
def eventually (a : F) : F := untilF top a
def always (a : F) : F := neg (eventually (neg a))
def allPaths (a : F) : F := can 0 a
def somePath (a : F) : F := neg (allPaths (neg a))
def ax (a : F) : F := allPaths (nextTime a)
def ag (a : F) : F := allPaths (always a)
def ex (a : F) : F := somePath (nextTime a)
def step (c : Coalition n) (a : F) : F := can c (nextTime a)

def isState : F → Bool
  | .atom _ | .bot | .can _ _ => true
  | .neg a => isState a
  | .conj a b => isState a && isState b
  | .nextTime _ | .untilF _ _ => false

/-- Substitution is simultaneous. The images are inserted as supplied. -/
def subst (image : Nat → F) : F → F
  | .atom p => image p
  | .bot => .bot
  | .neg a => .neg (subst image a)
  | .conj a b => .conj (subst image a) (subst image b)
  | .can c a => .can c (subst image a)
  | .nextTime a => .nextTime (subst image a)
  | .untilF a b => .untilF (subst image a) (subst image b)

def andList : List F → F
  | [] => top
  | [a] => a
  | a :: b :: rest => conj a (andList (b :: rest))

end Formula

/-- State-dependent actions and a total deterministic outcome function. -/
structure CGS (n : Nat) where
  State : Type u
  inhabitedState : Nonempty State
  Action : State → Fin n → Type u
  inhabitedAction : ∀ s i, Nonempty (Action s i)
  outcome : (s : State) → ((i : Fin n) → Action s i) → State
  value : Nat → State → Prop

namespace CGS
variable {n : Nat} (M : CGS.{u} n)
def Successor (s t : M.State) : Prop := ∃ move, M.outcome s move = t
def Path := {w : Nat → M.State // ∀ k, M.Successor (w k) (w (k+1))}

/-- The two arguments encode a nonempty state history: earlier states, then
the current state. Values on histories outside an outcome have no effect. -/
def Strategy (c : Coalition n) :=
  List M.State → (s : M.State) → (i : Fin n) → c.getLsbD i.val = true → M.Action s i

def Outcome (s : M.State) (c : Coalition n) (σ : M.Strategy c) (w : M.Path) : Prop :=
  w.val 0 = s ∧ ∀ k, ∃ joint : (i : Fin n) → M.Action (w.val k) i,
    (∀ i hi, joint i = σ ((List.range k).map w.val) (w.val k) i hi) ∧
    M.outcome (w.val k) joint = w.val (k+1)

def Holds : Formula n → M.Path → Nat → Prop
  | .atom p, w, k => M.value p (w.val k)
  | .bot, _, _ => False
  | .neg a, w, k => ¬ Holds a w k
  | .conj a b, w, k => Holds a w k ∧ Holds b w k
  | .nextTime a, w, k => Holds a w (k+1)
  | .untilF a b, w, k =>
    ∃ t, k ≤ t ∧ Holds b w t ∧ ∀ j, k ≤ j → j < t → Holds a w j
  | .can c a, w, k =>
    ∃ σ : M.Strategy c, ∀ v : M.Path, M.Outcome (w.val k) c σ v → Holds a v 0

end CGS

def Valid {n} (a : Formula n) : Prop :=
  ∀ (M : CGS.{u} n) (w : M.Path) (k : Nat), M.Holds a w k

end ATLstarNonfinite.ATL
