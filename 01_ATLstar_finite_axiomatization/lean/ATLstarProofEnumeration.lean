import ATLstarProofData

/-! Finite annotations for the proof checker can be enumerated by a natural
number. Encodings round-trip through a tree and a three-instruction stack
machine. The tag and dimension checks of the object calculus still run. -/
namespace ATLstar.ProofEnumeration

inductive Tree where
  | num (value : Nat)
  | pair (left right : Tree)
  deriving DecidableEq

class Codec (α : Type) where
  put : α → Tree
  read : Tree → Option α
  roundtrip (x : α) : read (put x) = some x

open Codec (put read)
attribute [simp] Codec.roundtrip

instance : Codec Nat where
  put := Tree.num
  read | .num k => some k | _ => none
  roundtrip _ := rfl

instance : Codec Bool where
  put b := .num (if b then 1 else 0)
  read | .num 0 => some false | .num 1 => some true | _ => none
  roundtrip b := by cases b <;> rfl

instance : Codec (BitVec n) where
  put b := .num b.toNat
  read | .num k => if k < 2^n then some (BitVec.ofNat n k) else none | _ => none
  roundtrip b := by simp [BitVec.isLt, BitVec.ofNat_toNat]

instance [Codec α] [Codec β] : Codec (α × β) where
  put x := .pair (put x.1) (put x.2)
  read | .pair a b => return (← read a, ← read b) | _ => none
  roundtrip x := by cases x; simp [Codec.roundtrip]

private def putList [Codec α] : List α → Tree
  | [] => .num 0
  | x :: xs => .pair (put x) (putList xs)

private def readList [Codec α] : Tree → Option (List α)
  | .num 0 => some []
  | .pair a as => return (← read a) :: (← readList as)
  | _ => none

instance [Codec α] : Codec (List α) where
  put := putList
  read := readList
  roundtrip xs := by induction xs <;> simp_all [putList, readList]

private def axiomTags : List AxiomTag :=
  [.p1, .p2, .p3, .p4, .p5, .p6, .p7, .p8, .t1, .t2, .t3, .t4, .t5, .t6, .t7, .t8, .c1, .c2, .c3, .c4, .a1, .a2, .a3, .a4, .a5, .a6, .lc]

theorem axiomTags_complete (tag : AxiomTag) : tag ∈ axiomTags := by cases tag <;> decide
theorem axiomTags_count : axiomTags.Nodup ∧ axiomTags.length = 27 := by decide

instance : Codec AxiomTag where
  put t := .num (axiomTags.idxOf t)
  read | .num k => axiomTags[k]? | _ => none
  roundtrip t := by cases t <;> rfl

private def putFormula : Formula n → Tree
  | .atom k => .pair (.num 0) (.num k)
  | .bot => .num 0
  | .neg a => .pair (.num 1) (putFormula a)
  | .conj a b => .pair (.num 2) (.pair (putFormula a) (putFormula b))
  | .can c a => .pair (.num 3) (.pair (put c) (putFormula a))
  | .nextTime a => .pair (.num 4) (putFormula a)
  | .untilF a b => .pair (.num 5) (.pair (putFormula a) (putFormula b))

private def readFormula : Tree → Option (Formula n)
  | .pair (.num 0) (.num k) => some (.atom k)
  | .num 0 => some .bot
  | .pair (.num 1) a => return .neg (← readFormula a)
  | .pair (.num 2) (.pair a b) => return .conj (← readFormula a) (← readFormula b)
  | .pair (.num 3) (.pair c a) => return .can (← read c) (← readFormula a)
  | .pair (.num 4) a => return .nextTime (← readFormula a)
  | .pair (.num 5) (.pair a b) => return .untilF (← readFormula a) (← readFormula b)
  | _ => none

instance : Codec (Formula n) where
  put := putFormula
  read := readFormula
  roundtrip a := by induction a <;> simp_all [putFormula, readFormula]

private abbrev WitnessFields (n : Nat) :=
  Nat × Nat × Coalition n × List (Formula n) × List Nat × List Nat × List Nat × List Nat × List Nat × List (Formula n) × List (Formula n) × List Bool × List (List Nat)

private def fields (w : WitnessRecord n) : WitnessFields n :=
  (w.inputs, w.extraStates, w.coalition, w.test, w.x, w.z, w.v, w.p, w.e, w.rho, w.follow, w.accept, w.delta)

private def witness (fs : WitnessFields n) : WitnessRecord n :=
  let (inputs, extraStates, coalition, test, x, z, v, p, e, rho, follow, accept, delta) := fs
  { inputs, extraStates, coalition, test, x, z, v, p, e, rho, follow, accept, delta }

instance : Codec (WitnessRecord n) where
  put w := put (fields w)
  read t := (read t).map witness
  roundtrip w := by simp; rfl

private def putInstruction : InstructionRecord n → Tree
  | .base tag a b d c e => .pair (.num 0) (put (tag, a, b, d, c, e))
  | .mp a b => .pair (.num 1) (put (a, b))
  | .necG a => .pair (.num 2) (put a)
  | .necA a => .pair (.num 3) (put a)
  | .monotone c a b => .pair (.num 4) (put (c, a, b))
  | .us xs a => .pair (.num 5) (put (xs, a))
  | .memory xs a => .pair (.num 6) (put (xs, a))
  | .witness r a => .pair (.num 7) (put (r, a))

private def readInstruction : Tree → Option (InstructionRecord n)
  | .pair (.num 0) x => do
    let (tag, a, b, d, c, e) ← read (α := AxiomTag × Formula n × Formula n × Formula n × Coalition n × Coalition n) x
    return .base tag a b d c e
  | .pair (.num 1) x => do
    let (a, b) ← read (α := Formula n × Formula n) x
    return .mp a b
  | .pair (.num 2) x => do
    let a ← read (α := Formula n) x
    return .necG a
  | .pair (.num 3) x => do
    let a ← read (α := Formula n) x
    return .necA a
  | .pair (.num 4) x => do
    let (c, a, b) ← read (α := Coalition n × Formula n × Formula n) x
    return .monotone c a b
  | .pair (.num 5) x => do
    let (xs, a) ← read (α := List (Nat × Formula n) × Formula n) x
    return .us xs a
  | .pair (.num 6) x => do
    let (xs, a) ← read (α := List (Nat × Formula n) × Formula n) x
    return .memory xs a
  | .pair (.num 7) x => do
    let (r, a) ← read (α := WitnessRecord n × Formula n) x
    return .witness r a
  | _ => none

instance : Codec (InstructionRecord n) where
  put := putInstruction
  read := readInstruction
  roundtrip r := by cases r <;> simp [putInstruction, readInstruction]

/-- Instructions act on a stack of trees. Numerals are emitted in binary. -/
private inductive Op where
  | zero | twice | twicePlusOne | pair

private def step : Op → List Tree → Option (List Tree)
  | .zero, stack => some (.num 0 :: stack)
  | .twice, .num k :: stack => some (.num (2*k) :: stack)
  | .twicePlusOne, .num k :: stack => some (.num (2*k+1) :: stack)
  | .pair, b :: a :: stack => some (.pair a b :: stack)
  | _, _ => none

private def run : List Op → List Tree → Option (List Tree)
  | [], stack => some stack
  | op :: rest, stack => (step op stack).bind (run rest)

private theorem run_append (xs ys : List Op) (stack : List Tree) :
    run (xs ++ ys) stack = (run xs stack).bind (run ys) := by
  induction xs generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, run]
    cases step x stack <;> simp [ih]

private def numeral (k : Nat) : List Op :=
  if h : k=0 then [.zero]
  else numeral (k/2) ++ [if k%2=0 then .twice else .twicePlusOne]
termination_by k
decreasing_by omega

private theorem run_numeral (k : Nat) (stack : List Tree) :
    run (numeral k) stack = some (.num k :: stack) := by
  rw [numeral]
  split
  · rename_i h
    subst k
    rfl
  · rw [run_append, run_numeral (k/2)]
    split <;> simp [run, step] <;> omega
termination_by k
decreasing_by omega

private def emit : Tree → List Op
  | .num k => numeral k
  | .pair a b => emit a ++ (emit b ++ [.pair])

private theorem run_emit (t : Tree) (stack : List Tree) :
    run (emit t) stack = some (t :: stack) := by
  induction t generalizing stack with
  | num k => exact run_numeral k stack
  | pair a b ha hb => simp [emit, run_append, ha, hb, run, step]

private def digit : Op → Nat
  | .zero => 1 | .twice => 2 | .twicePlusOne => 3 | .pair => 4

private def ofDigit : Nat → Option Op
  | 1 => some .zero | 2 => some .twice | 3 => some .twicePlusOne | 4 => some .pair
  | _ => none

private def number : List Op → Nat
  | [] => 0
  | x :: xs => 8 * number xs + digit x

private def program (k : Nat) : Option (List Op) :=
  if h : k=0 then some []
  else return (← ofDigit (k%8)) :: (← program (k/8))
termination_by k
decreasing_by omega

private theorem program_number (ops : List Op) : program (number ops) = some ops := by
  induction ops with
  | nil => simp [number, program]
  | cons x xs ih =>
    have bounds : 0 < digit x ∧ digit x < 8 := by cases x <;> decide
    have nonzero : 8 * number xs + digit x ≠ 0 := by omega
    have parsed : ofDigit (digit x) = some x := by cases x <;> rfl
    simp only [number]
    rw [program, dite_eq_right nonzero, show (8*number xs+digit x)%8=digit x by omega,
      show (8*number xs+digit x)/8=number xs by omega, parsed, ih]
    rfl

def encode [Codec α] (x : α) : Nat := number (emit (put x))

def decode [Codec α] (k : Nat) : Option α := do
  let ops ← program k
  let [t] ← run ops [] | none
  read t

theorem decode_encode [Codec α] (x : α) : decode (encode x) = some x := by
  simp [decode, encode, program_number, run_emit]

/-- Run the original record checker on the candidate indexed by k. -/
def checkCode (k : Nat) (a : Formula n) : Bool :=
  match decode (α := List (InstructionRecord n)) k with
  | some records => checkRecords records a
  | none => false

theorem provable_iff_code (a : Formula n) :
    Provable a ↔ ∃ k, checkCode k a = true := by
  rw [provable_iff_checked_records]
  constructor
  · rintro ⟨rs, h⟩
    exact ⟨encode rs, by simpa [checkCode, decode_encode] using h⟩
  · rintro ⟨k, h⟩
    unfold checkCode at h
    split at h
    · exact ⟨_, h⟩
    · contradiction

end ATLstar.ProofEnumeration
