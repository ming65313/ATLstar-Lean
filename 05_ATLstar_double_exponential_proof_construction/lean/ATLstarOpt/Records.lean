import ATLstarOpt.Completeness
import ATLstarProofEnumeration

namespace ATLstar.Opt
open ProofEnumeration Codec
universe u
variable {n : Nat}

instance : Codec (Request n) where
  put r := put (r.C,r.pos,r.goal,r.start,r.cont)
  read x := do
    let (c,p,a,s,t) ← read (α := Coalition n × Bool × Formula n × Formula n × Formula n) x
    return ⟨c,p,a,s,t⟩
  roundtrip r := by simp

private theorem recover {m : Nat} (r : Family n m) :
    Instruction.witness (List.ofFn r).length (List.ofFn r).get = .witness m r := by
  have aux (l : List (Request n)) (e : l.length=m)
      (h : ∀ i, l.get i = r (Fin.cast e i)) : Instruction.witness l.length l.get = .witness m r := by
    subst m
    exact congrArg _ (funext h)
  exact aux _ (by simp) (by intro i; simp; rfl)
private def putInstruction : Instruction n → Tree
  | .base tag a b d => .pair (.num 0) (put (tag, a, b, d))
  | .mp a b => .pair (.num 1) (put (a, b))
  | .necG a => .pair (.num 2) (put a)
  | .necA a => .pair (.num 3) (put a)
  | .grand a => .pair (.num 4) (put a)
  | .us xs a => .pair (.num 5) (put (xs, a))
  | .memory xs a => .pair (.num 6) (put (xs, a))
  | .witness _ r => .pair (.num 7) (put (List.ofFn r))

private def readInstruction : Tree → Option (Instruction n)
  | .pair (.num 0) x => do
    let (tag, a, b, d) ← read (α := AxiomTag × Formula n × Formula n × Formula n) x
    return .base tag a b d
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
    let a ← read (α := Formula n) x
    return .grand a
  | .pair (.num 5) x => do
    let (xs, a) ← read (α := List (Nat × Formula n) × Formula n) x
    return .us xs a
  | .pair (.num 6) x => do
    let (xs, a) ← read (α := List (Nat × Formula n) × Formula n) x
    return .memory xs a
  | .pair (.num 7) x => do
    let rs ← read (α := List (Request n)) x
    return .witness rs.length rs.get
  | _ => none

instance : Codec (Instruction n) where
  put := putInstruction
  read := readInstruction
  roundtrip r := by cases r <;> simp [putInstruction, readInstruction, recover]


def verify (a : Formula n) (k : Nat) : Bool :=
  match decode (α := List (Instruction n)) k with
  | none => false
  | some p => check p a && decide (specials p=[.ws,.mf])

theorem verify_iff (a : Formula n) : Valid.{u} a ↔ ∃ k, verify a k=true := by
  constructor
  · intro h
    obtain ⟨p,hp,sp⟩ := complete (valid_to_finiteValid h)
    exact ⟨encode p,by simp [verify,decode_encode,hp,sp]⟩
  · rintro ⟨k,h⟩
    unfold verify at h
    split at h
    · contradiction
    · exact sound (check_sound (Bool.and_eq_true_iff.mp h).1)

end ATLstar.Opt
