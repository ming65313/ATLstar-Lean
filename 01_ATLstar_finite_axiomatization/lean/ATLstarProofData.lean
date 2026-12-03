import ATLstarChecker

/-! Finite annotations. Witness instructions in the checker use functions on
finite domains. Here they are represented by ordinary lists, including each
row of the transition table. Decoding checks dimensions and target bounds. -/
namespace ATLstar
variable {n : Nat}

structure WitnessRecord (n : Nat) where
  inputs : Nat
  extraStates : Nat
  coalition : Coalition n
  test : List (Formula n)
  x : List Nat
  z : List Nat
  v : List Nat
  p : List Nat
  e : List Nat
  rho : List (Formula n)
  follow : List (Formula n)
  accept : List Bool
  delta : List (List Nat)

private def readTable {α : Type} (size : Nat) (xs : List α) : Option (Fin size → α) :=
  if h : xs.length = size then some (fun i => xs[i.val]'(h ▸ i.isLt)) else none

private theorem readTable_ofFn {α : Type} {size : Nat} (f : Fin size → α) :
    readTable size (List.ofFn f) = some f := by
  simp [readTable]

private theorem mapM_ofFn {α β : Type} {size : Nat} (read : α → Option β)
    (src : Fin size → α) (dst : Fin size → β) (h : ∀ i, read (src i) = some (dst i)) :
    (List.ofFn src).mapM read = some (List.ofFn dst) := by
  induction size with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ, List.mapM_cons, h, Option.pure_def]
    rw [ih (fun i => src i.succ) (fun i => dst i.succ) (fun i => h i.succ)]
    rfl

def WitnessData.encode (w : WitnessData n) : WitnessRecord n where
  inputs := w.inputs
  extraStates := w.extraStates
  coalition := w.coalition
  test := List.ofFn w.test
  x := List.ofFn w.x
  z := List.ofFn w.z
  v := List.ofFn w.v
  p := List.ofFn w.p
  e := List.ofFn w.e
  rho := List.ofFn w.rho
  follow := List.ofFn w.follow
  accept := List.ofFn w.accept
  delta := List.ofFn fun i => List.ofFn fun j : Fin (2 ^ w.inputs) => (w.delta i (.ofFin j)).val

private def readTarget (states target : Nat) : Option (Fin states) :=
  if h : target < states then some ⟨target, h⟩ else none

private def readRow (inputs states : Nat) (row : List Nat) :
    Option (BitVec inputs → Fin states) := do
  let bounded ← row.mapM (readTarget states)
  let table ← readTable (2 ^ inputs) bounded
  return fun bits => table bits.toFin

private theorem readRow_encode {inputs states} (f : BitVec inputs → Fin states) :
    readRow inputs states (List.ofFn fun j : Fin (2 ^ inputs) => (f (.ofFin j)).val) = some f := by
  have bound (j : Fin (2 ^ inputs)) : readTarget states (f (.ofFin j)).val = some (f (.ofFin j)) := by
    simp [readTarget]
  have table : (List.ofFn fun j : Fin (2 ^ inputs) => (f (.ofFin j)).val).mapM (readTarget states) =
      some (List.ofFn fun j => f (.ofFin j)) := by
    exact mapM_ofFn _ _ _ bound
  unfold readRow
  rw [table]
  simp only [readTable_ofFn, pure, Bind.bind, Option.bind]

def WitnessRecord.decode (d : WitnessRecord n) : Option (WitnessData n) := do
  let states := d.extraStates+1
  let test ← readTable d.inputs d.test
  let x ← readTable d.inputs d.x
  let z ← readTable states d.z
  let v ← readTable states d.v
  let p ← readTable states d.p
  let e ← readTable states d.e
  let rho ← readTable states d.rho
  let follow ← readTable states d.follow
  let accept ← readTable states d.accept
  let rows ← d.delta.mapM (readRow d.inputs states)
  let delta ← readTable states rows
  return { inputs := d.inputs, extraStates := d.extraStates, coalition := d.coalition,
           test, x, z, v, p, e, rho, follow, accept, delta }

theorem WitnessRecord.decode_encode (w : WitnessData n) : w.encode.decode = some w := by
  have rows : w.encode.delta.mapM (readRow w.inputs (w.extraStates+1)) =
      some (List.ofFn w.delta) := by
    exact mapM_ofFn _ _ _ (fun i => readRow_encode (w.delta i))
  simp only [WitnessRecord.decode, WitnessData.encode] at rows ⊢
  simp only [readTable_ofFn, rows, Bind.bind, Option.bind, pure]

/-- Every field in this wire representation is an integer, bit vector, syntax
tree, tag, or finite list/product of such data. -/
inductive InstructionRecord (n : Nat) where
  | base (tag : AxiomTag) (a b d : Formula n) (c e : Coalition n)
  | mp (a b : Formula n)
  | necG (a : Formula n)
  | necA (a : Formula n)
  | monotone (c : Coalition n) (a b : Formula n)
  | us (table : List (Nat × Formula n)) (a : Formula n)
  | memory (updates : List (Nat × Formula n)) (a : Formula n)
  | witness (record : WitnessRecord n) (a : Formula n)

def Instruction.encode : Instruction n → InstructionRecord n
  | .base tag a b d c e => .base tag a b d c e
  | .mp a b => .mp a b
  | .necG a => .necG a
  | .necA a => .necA a
  | .monotone c a b => .monotone c a b
  | .us t a => .us t a
  | .memory t a => .memory t a
  | .witness w a => .witness w.encode a

def InstructionRecord.decode : InstructionRecord n → Option (Instruction n)
  | .base tag a b d c e => some (.base tag a b d c e)
  | .mp a b => some (.mp a b)
  | .necG a => some (.necG a)
  | .necA a => some (.necA a)
  | .monotone c a b => some (.monotone c a b)
  | .us t a => some (.us t a)
  | .memory t a => some (.memory t a)
  | .witness record a => record.decode.map fun w => .witness w a

theorem InstructionRecord.decode_encode (r : Instruction n) : r.encode.decode = some r := by
  cases r <;> simp [Instruction.encode, decode, WitnessRecord.decode_encode]

def checkRecords (records : List (InstructionRecord n)) (a : Formula n) : Bool :=
  match records.mapM InstructionRecord.decode with
  | some lines => check lines a
  | none => false

theorem provable_iff_checked_records (a : Formula n) :
    Provable a ↔ ∃ records, checkRecords records a = true := by
  constructor
  · intro h
    obtain ⟨lines, ok⟩ := check_complete h
    have decode (rs : List (Instruction n)) :
        (rs.map Instruction.encode).mapM InstructionRecord.decode = some rs := by
      induction rs with
      | nil => rfl
      | cons r rs ih => simp [List.mapM_cons, InstructionRecord.decode_encode, ih]
    exact ⟨lines.map Instruction.encode, by simpa [checkRecords, decode] using ok⟩
  · rintro ⟨records, h⟩
    unfold checkRecords at h
    split at h
    · exact check_sound h
    · contradiction

end ATLstar
