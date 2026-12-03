import Std

/-! The statement of the ATL* finite axiomatization. Read `MainClaim` at the
end first. This file specifies the concrete calculus; it does not postulate
its soundness or completeness. It uses only the Lean 4 standard library. -/
namespace ATLstar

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
def iffF (a b : F) : F := conj (imp a b) (imp b a)
def eventually (a : F) : F := untilF top a
def always (a : F) : F := neg (eventually (neg a))
def allPaths (a : F) : F := can 0 a
def somePath (a : F) : F := neg (allPaths (neg a))
def ax (a : F) : F := allPaths (nextTime a)
def ag (a : F) : F := allPaths (always a)
def ex (a : F) : F := somePath (nextTime a)
def step (c : Coalition n) (a : F) : F := can c (nextTime a)
def dualStep (c : Coalition n) (a : F) : F := neg (step c (neg a))

def isState : F → Bool
  | .atom _ | .bot | .can _ _ => true
  | .neg a => isState a
  | .conj a b => isState a && isState b
  | .nextTime _ | .untilF _ _ => false

def letters : F → List Nat
  | .atom p => [p]
  | .bot => []
  | .neg a | .nextTime a | .can _ a => letters a
  | .conj a b | .untilF a b => letters a ++ letters b

def ltlOver (alphabet : List Nat) : F → Bool
  | .atom p => alphabet.contains p
  | .bot => true
  | .neg a | .nextTime a => ltlOver alphabet a
  | .conj a b | .untilF a b => ltlOver alphabet a && ltlOver alphabet b
  | .can _ _ => false

/-- Substitution is simultaneous. The images are inserted as supplied. -/
def subst (image : Nat → F) : F → F
  | .atom p => image p
  | .bot => .bot
  | .neg a => .neg (subst image a)
  | .conj a b => .conj (subst image a) (subst image b)
  | .can c a => .can c (subst image a)
  | .nextTime a => .nextTime (subst image a)
  | .untilF a b => .untilF (subst image a) (subst image b)

def replace (table : List (Nat × F)) : F → F :=
  subst fun p => match table.find? (fun entry => entry.1 == p) with
    | some entry => entry.2
    | none => atom p

def andList : List F → F
  | [] => top
  | [a] => a
  | a :: b :: rest => conj a (andList (b :: rest))

def orList : List F → F
  | [] => bot
  | [a] => a
  | a :: b :: rest => disj a (orList (b :: rest))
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

/-- Existence of a finite enumeration, with no enumeration needed to give semantics. -/
def FinitelyMany (α : Type u) : Prop :=
  ∃ k : Nat, ∃ enumerate : Fin k → α, ∀ x, ∃ i, enumerate i = x

def IsFinite : Prop :=
  FinitelyMany M.State ∧ ∀ s i, FinitelyMany (M.Action s i)
end CGS

def Valid {n} (a : Formula n) : Prop :=
  ∀ (M : CGS.{u} n) (w : M.Path) (k : Nat), M.Holds a w k

def FiniteValid {n} (a : Formula n) : Prop :=
  ∀ (M : CGS.{u} n), M.IsFinite → ∀ (w : M.Path) (k : Nat), M.Holds a w k

theorem valid_to_finiteValid {n} {a : Formula n} (h : Valid.{u} a) :
    FiniteValid.{u} a := fun M _ w k => h M w k

open Formula

inductive AxiomTag where
  | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8
  | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8
  | c1 | c2 | c3 | c4 | a1 | a2 | a3 | a4 | a5 | a6 | lc
  deriving DecidableEq

/-- Expand one of the manuscript's 27 axiom schemata. Only arguments used
by the chosen schema matter. State-formula and coalition tests are local. -/
def axiomInstance {n} (tag : AxiomTag) (a b d : Formula n) (c e : Coalition n) :
    Option (Formula n) :=
  let grand : Coalition n := ~~~(0 : BitVec n)
  match tag with
  | .p1 => some (imp a (imp b a))
  | .p2 => some (imp (imp a (imp b d)) (imp (imp a b) (imp a d)))
  | .p3 => some (imp (imp a d) (imp (imp (neg a) d) d))
  | .p4 => some (neg bot)
  | .p5 => some (imp a (neg (neg a)))
  | .p6 => some (imp a (imp b (conj a b)))
  | .p7 => some (imp (neg a) (neg (conj a b)))
  | .p8 => some (imp (neg b) (neg (conj a b)))
  | .t1 => some (iffF (eventually (neg (neg a))) (eventually a))
  | .t2 => some (iffF (nextTime (neg a)) (neg (nextTime a)))
  | .t3 => some (imp (nextTime (imp a b)) (imp (nextTime a) (nextTime b)))
  | .t4 => some (imp (always (imp a b)) (imp (always a) (always b)))
  | .t5 => some (imp (always a) (andList [a, nextTime a, nextTime (always a)]))
  | .t6 => some (imp (always (imp a (nextTime a))) (imp a (always a)))
  | .t7 => some (iffF (untilF a b) (disj b (conj a (nextTime (untilF a b)))))
  | .t8 => some (imp (untilF a b) (eventually b))
  | .c1 => some (step c top)
  | .c2 => some (neg (step c bot))
  | .c3 => if a.isState && b.isState && ((c &&& e) == 0) then
      some (imp (conj (step c a) (step e b)) (step (c ||| e) (conj a b))) else none
  | .c4 => if a.isState then some (imp (neg (step 0 (neg a))) (step grand a)) else none
  | .a1 => some (imp (allPaths (imp a b)) (imp (allPaths a) (allPaths b)))
  | .a2 => some (imp (allPaths a) a)
  | .a3 => some (imp (allPaths a) (allPaths (allPaths a)))
  | .a4 => some (imp a (allPaths (somePath a)))
  | .a5 => if a.isState then some (imp a (allPaths a)) else none
  | .a6 => some (imp (ax a) (nextTime (allPaths a)))
  | .lc => if a.isState && b.isState then
      some (imp (ag (imp a (ex (untilF b a)))) (imp a (somePath (always (untilF b a)))))
    else none

def avoids {n} (a : Formula n) (ps : List Nat) : Bool :=
  a.letters.all fun p => !(ps.contains p)

/-- A Boolean combination of memory bits and state tests free of those bits. -/
def memoryTest {n} (bits : List Nat) : Formula n → Bool
  | .atom _ | .bot => true
  | .neg a => memoryTest bits a
  | .conj a b => memoryTest bits a && memoryTest bits b
  | .can c a => avoids (.can c a) bits
  | _ => false

abbrev Clause (n : Nat) := List (Formula n) × Formula n

def memoryCondition {n} (updates : List (Nat × Formula n)) : Formula n :=
  let bits := updates.map Prod.fst
  let initial := andList (bits.map fun p => neg (atom p))
  let laws := updates.map fun (p, θ) =>
    conj (imp θ (ax (atom p))) (imp (neg θ) (ax (neg (atom p))))
  conj initial (ag (andList laws))

def memoryClause {n} (updates : List (Nat × Formula n)) (a : Formula n) :
    Option (Clause n) :=
  let bits := updates.map Prod.fst
  if decide bits.Nodup && a.isState && avoids a bits &&
      updates.all (fun entry => memoryTest bits entry.2) then
    some ([imp (memoryCondition updates) a], a)
  else none

/-- Zero-based state numbers, a nonempty finite automaton, and finite tables.
The letters x,z,v are template letters; p,e are candidate/witness letters. -/
structure WitnessData (n : Nat) where
  inputs : Nat
  extraStates : Nat
  coalition : Coalition n
  test : Fin inputs → Formula n
  x : Fin inputs → Nat
  z : Fin (extraStates+1) → Nat
  v : Fin (extraStates+1) → Nat
  p : Fin (extraStates+1) → Nat
  e : Fin (extraStates+1) → Nat
  rho : Fin (extraStates+1) → Formula n
  follow : Fin (extraStates+1) → Formula n
  accept : Fin (extraStates+1) → Bool
  delta : Fin (extraStates+1) → BitVec inputs → Fin (extraStates+1)

namespace WitnessData
variable {n : Nat} (w : WitnessData n)

def pattern (bits : BitVec w.inputs) (input : Fin w.inputs → Formula n) : Formula n :=
  let js := List.finRange w.inputs
  conj (andList ((js.filter fun j => bits.getLsbD j.val).map input))
       (andList ((js.filter fun j => !(bits.getLsbD j.val)).map fun j => neg (input j)))

def parity : Formula n :=
  let states := List.finRange (w.extraStates+1)
  let z (i) : Formula n := atom (w.z i)
  orList ((states.filter w.accept).map fun i =>
    conj (always (eventually (z i)))
      (andList ((states.filter fun h => decide (h < i)).map fun h =>
        eventually (always (neg (z h))))))

def runLaw : Formula n :=
  let states := List.finRange (w.extraStates+1)
  let z (i) : Formula n := atom (w.z i)
  let patterns := (List.range (2 ^ w.inputs)).map (BitVec.ofNat w.inputs)
  let exclusive := andList (states.flatMap fun i =>
    (states.filter fun h => h != i).map fun h => neg (conj (z i) (z h)))
  let transitions := andList (states.flatMap fun i => patterns.map fun bits =>
    imp (conj (z i) (w.pattern bits (fun j => atom (w.x j)))) (nextTime (z (w.delta i bits))))
  always (andList [orList (states.map z), exclusive, transitions])

def followLaw : Formula n :=
  always (andList ((List.finRange (w.extraStates+1)).map fun h =>
    imp (atom (w.z h)) (nextTime (atom (w.v h)))))

def certificate : Formula n :=
  imp w.runLaw (andList ((List.finRange (w.extraStates+1)).map fun i => imp (atom (w.z i))
    (conj (iffF (w.rho i) w.parity) (iffF (w.follow i) w.followLaw))))

def inputsTable := (List.finRange w.inputs).map fun j => (w.x j, w.test j)
def marksTable := (List.finRange (w.extraStates+1)).map fun i => (w.v i, atom (n := n) (w.e i))
def objective (i) := (w.rho i).replace w.inputsTable
def marked (i) := (w.follow i).replace (w.inputsTable ++ w.marksTable)

def oneStep (i : Fin (w.extraStates+1)) (bits : BitVec w.inputs) : Formula n :=
  let j := w.delta i bits
  let p h := atom (n := n) (w.p h)
  let e := atom (w.e i)
  let win := imp (p i) (step w.coalition (conj e (p j)))
  let lose := imp (neg (p i)) (dualStep w.coalition (conj e (neg (p j))))
  imp (w.pattern bits w.test) (conj win lose)

def condition (i : Fin (w.extraStates+1)) : Formula n :=
  let patterns := (List.range (2 ^ w.inputs)).map (BitVec.ofNat w.inputs)
  conj (andList (patterns.map (w.oneStep i)))
    (allPaths (imp (w.marked i) (iffF (atom (w.p i)) (w.objective i))))

def witnessCondition : Formula n := ag (andList ((List.finRange (w.extraStates+1)).map w.condition))
end WitnessData

def witnessClause {n} (w : WitnessData n) (η : Formula n) : Option (Clause n) := do
  let js := List.finRange w.inputs
  let states := List.finRange (w.extraStates+1)
  let lettersX := js.map w.x
  let lettersV := states.map w.v
  let reserved := lettersX ++ states.map w.z ++ lettersV ++ states.map w.e
  let names := reserved ++ states.map w.p
  guard (decide names.Nodup && η.isState && avoids η reserved)
  guard (js.all fun j => (w.test j).isState && avoids (w.test j) names)
  guard (states.all fun i => (w.rho i).ltlOver lettersX &&
    (w.follow i).ltlOver (lettersX ++ lettersV))
  let candidates := states.map fun i => (w.p i, can w.coalition (w.objective i))
  return ([conj w.certificate (imp w.witnessCondition η)], η.replace candidates)

/-- One axiom case and seven rule cases. Each instruction expands to at most two premises. -/
inductive Instruction (n : Nat) where
  | base (tag : AxiomTag) (a b d : Formula n) (c e : Coalition n)
  | mp (a b : Formula n)
  | necG (a : Formula n)
  | necA (a : Formula n)
  | monotone (c : Coalition n) (a b : Formula n)
  | us (table : List (Nat × Formula n)) (a : Formula n)
  | memory (updates : List (Nat × Formula n)) (a : Formula n)
  | witness (w : WitnessData n) (a : Formula n)

def expand {n} : Instruction n → Option (Clause n)
  | .base tag a b d c e => (axiomInstance tag a b d c e).map fun f => ([], f)
  | .mp a b => some ([a, imp a b], b)
  | .necG a => some ([a], always a)
  | .necA a => some ([a], allPaths a)
  | .monotone c a b => if a.isState && b.isState then
      some ([imp a b], imp (step c a) (step c b)) else none
  | .us table a => if decide (table.map Prod.fst).Nodup && table.all (fun pair => pair.2.isState)
      then some ([a], a.replace table) else none
  | .memory updates a => memoryClause updates a
  | .witness w a => witnessClause w a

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

/-- Manuscript theorem, quantified over arbitrary positive finite agent counts.
The first equivalence relates the independent derivation relation and the checker;
the next two are the three-way equivalence of the paper. A definition of a
proposition requests a proof without adding it to Lean's axiom environment. -/
def MainClaim : Prop :=
  ∀ (n : Nat), 0 < n → ∀ a : Formula n,
    (Provable a ↔ ∃ proof : List (Instruction n), check proof a = true) ∧
    (Provable a ↔ FiniteValid.{u} a) ∧ (FiniteValid.{u} a ↔ Valid.{u} a)

/-- Assemble the checker characterization, soundness, and finite completeness. -/
theorem mainClaim_of_parts
    (checker : ∀ {n} (a : Formula n),
      Provable a ↔ ∃ proof : List (Instruction n), check proof a = true)
    (sound : ∀ {n}, 0 < n → ∀ a : Formula n, Provable a → Valid.{u} a)
    (completeFinite : ∀ {n}, 0 < n → ∀ a : Formula n, FiniteValid.{u} a → Provable a) :
    MainClaim.{u} := by
  intro n hn a
  exact ⟨checker a,
    ⟨fun h => valid_to_finiteValid (sound hn a h), completeFinite hn a⟩,
    ⟨fun h => sound hn a (completeFinite hn a h), valid_to_finiteValid⟩⟩

end ATLstar
