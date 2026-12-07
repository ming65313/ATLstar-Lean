import ATLstarPast.Syntax

/-! The calculus contains the templates from the expanded list. Coalition
    restrictions are resolved when the finite list is built, not by inference. -/
namespace ATLstarPast

structure Rule (n : Nat) where
  premises : List (Template n)
  conclusion : Template n
  deriving DecidableEq, Repr

namespace Calculus
open Expr

variable {n : Nat}
local notation "T" => Template n
local notation "a" => Expr.atom (Hole.state 0)
local notation "b" => Expr.atom (Hole.state 1)
local notation "c" => Expr.atom (Hole.state 2)
local notation "d" => Expr.atom (Hole.state 3)
local notation "p" => Expr.atom (Hole.path 0)
local notation "q" => Expr.atom (Hole.path 1)
local notation "r" => Expr.atom (Hole.path 2)
local notation "s" => Expr.atom (Hole.path 3)

def zeroPremise (t : T) : Rule n := ⟨[], t⟩

def propositionalRules (n : Nat) : List (Rule n) := [
  zeroPremise (imp p (imp q p)),
  zeroPremise (imp (imp p (imp q r)) (imp (imp p q) (imp p r))),
  zeroPremise (imp (imp (neg q) (neg p)) (imp p q)),
  zeroPremise (imp (conj p q) p),
  zeroPremise (imp (conj p q) q),
  zeroPremise (imp p (imp q (conj p q))),
  zeroPremise (neg bot),
  ⟨[p, imp p q], q⟩
]

def futureRules (n : Nat) : List (Rule n) := [
  zeroPremise (iffF (eventually (neg (neg p))) (eventually p)),
  zeroPremise (iffF (nextTime (neg p)) (neg (nextTime p))),
  zeroPremise (imp (nextTime (imp p q)) (imp (nextTime p) (nextTime q))),
  zeroPremise (imp (always (imp p q)) (imp (always p) (always q))),
  zeroPremise (imp (always p) (conj p (conj (nextTime p) (nextTime (always p))))),
  zeroPremise (imp (always (imp p (nextTime p))) (imp p (always p))),
  zeroPremise (iffF (untilF p q) (disj q (conj p (nextTime (untilF p q))))),
  zeroPremise (imp (untilF p q) (eventually q)),
  ⟨[p], always p⟩
]

def pastRules (n : Nat) : List (Rule n) := [
  zeroPremise (imp (previous (imp p q)) (imp (previous p) (previous q))),
  zeroPremise (imp (historically (imp p q)) (imp (historically p) (historically q))),
  zeroPremise (imp (previous p) (previous top)),
  zeroPremise (iffF (previous (neg p)) (conj (previous top) (neg (previous p)))),
  zeroPremise (iffF (nextTime (previous p)) p),
  zeroPremise (iffF (previous (nextTime p)) (conj (previous top) p)),
  zeroPremise (iffF (since p q) (disj q (conj p (previous (since p q))))),
  zeroPremise (imp (historically (imp p (previous p))) (imp p (historically p))),
  zeroPremise (since top (neg (previous top))),
  ⟨[p], historically p⟩,
  ⟨[p], imp (previous top) (previous p)⟩,
  ⟨[iffF p q, iffF r s], iffF (since p r) (since q s)⟩
]

def pathRules (n : Nat) : List (Rule n) := [
  zeroPremise (imp (allPaths (imp p q)) (imp (allPaths p) (allPaths q))),
  zeroPremise (imp (allPaths p) p),
  zeroPremise (imp (allPaths p) (allPaths (allPaths p))),
  zeroPremise (imp p (allPaths (somePath p))),
  zeroPremise (imp a (allPaths a)),
  zeroPremise (imp (allPaths (nextTime p)) (nextTime (allPaths p))),
  zeroPremise (iffF (allPaths (previous a)) (previous a)),
  zeroPremise (iffF (allPaths (since a b)) (since a b)),
  ⟨[p], allPaths p⟩
]

/-- Selects the direct or dual modality when constructing the list. -/
inductive Polarity where
  | direct | dual
  deriving DecidableEq, Repr

def op {Atom : Type} (pol : Polarity) (coalition : Coalition n) (arg : Expr n Atom) :
    Expr n Atom :=
  match pol with
  | .direct => can coalition arg
  | .dual => dual coalition arg

def normalRules (n : Nat) (pol : Polarity) (coalition : Coalition n) : List (Rule n) :=
  let modal := op pol coalition
  [
    zeroPremise (iffF (modal (conj a p)) (conj a (modal p))),
    zeroPremise (iffF (modal (nextTime p)) (modal (nextTime (modal p)))),
    ⟨[imp p q], imp (modal p) (modal q)⟩
  ]

/-- Expands the four progress schemata for a fixed coalition and polarity. -/
def progressRules (n : Nat) (pol : Polarity) (coalition : Coalition n) : List (Rule n) :=
  let modal := op pol coalition
  let beforeExit := modal (disj (untilF a b) (conj (always a) p))
  let guarded := conj a beforeExit
  let residual := modal p
  let beforeChange := conj residual (neg d)
  let stop := untilF a (conj a b)
  let round := untilF a (conj a (conj c (nextTime d)))
  [
    ⟨[iffF (nextTime p) p],
      imp beforeExit (modal (disj (untilF guarded b) (conj (always guarded) p)))⟩,
    ⟨[imp (neg d) (iffF p (nextTime p))],
      imp residual (modal (disj (untilF beforeChange (conj residual d))
        (conj (always beforeChange) p)))⟩,
    zeroPremise (imp
      (modal (disj (untilF a (disj b (conj c (modal (nextTime d))))) p))
      (modal (disj (untilF a (disj b (conj c (nextTime d)))) p))),
    ⟨[imp d a, iffF (nextTime p) p,
       imp d (modal (disj stop (disj round (conj (always a) p))))],
      imp d (modal (disj stop (conj (always a) (disj (always (eventually c)) p))))⟩
  ]

def disjoint (left right : Coalition n) : Prop := (left &&& right) = 0
def contained (left right : Coalition n) : Prop := (left &&& right) = left

def disjointRule (left right : Coalition n) : Rule n :=
  zeroPremise (imp (conj (can left p) (can right q)) (can (left ||| right) (conj p q)))

def subtractionRule (left right : Coalition n) : Rule n :=
  zeroPremise (imp (conj (can left p) (dual right q)) (dual (right &&& ~~~left) (conj p q)))

def pairRules (left right : Coalition n) : List (Rule n) :=
  (if (left &&& right) = 0 then [disjointRule left right] else []) ++
  (if (left &&& right) = left then [subtractionRule left right] else [])

def grand (n : Nat) : Coalition n := ~~~(0 : BitVec n)

def coalitionRules (coalition : Coalition n) : List (Rule n) :=
  [zeroPremise (can coalition top), zeroPremise (neg (can coalition bot))] ++
  normalRules n .direct coalition ++ normalRules n .dual coalition ++
  progressRules n .direct coalition ++ progressRules n .dual coalition

def coalitions (n : Nat) : List (Coalition n) :=
  (List.finRange (2 ^ n)).map BitVec.ofFin

theorem mem_coalitions (coalition : Coalition n) : coalition ∈ coalitions n := by
  cases coalition with
  | ofFin i => exact List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩

def rules (n : Nat) : List (Rule n) :=
  propositionalRules n ++ futureRules n ++ pastRules n ++ pathRules n ++
  [zeroPremise (iffF (can (grand n) p) (somePath p))] ++
  (coalitions n).flatMap coalitionRules ++
  (coalitions n).flatMap (fun left => (coalitions n).flatMap (pairRules left))

end Calculus

/-- The only proof constructors are fixed-template inference and theorem-level
    substitution of state formulas for proposition letters. -/
inductive Derivable {n : Nat} (rules : List (Rule n)) : Formula n → Prop where
  | infer (rule : Rule n) (listed : rule ∈ rules)
      (state : Nat → Formula.State n) (path : Nat → Formula n)
      (premises : ∀ p ∈ rule.premises, Derivable rules (Template.instantiate state path p)) :
      Derivable rules (Template.instantiate state path rule.conclusion)
  | uniformSubstitution (f : Formula n) (image : Nat → Formula.State n)
      (proof : Derivable rules f) : Derivable rules (Expr.subst (fun p => (image p).val) f)

abbrev Proves {n : Nat} : Formula n → Prop := Derivable (Calculus.rules n)

end ATLstarPast


