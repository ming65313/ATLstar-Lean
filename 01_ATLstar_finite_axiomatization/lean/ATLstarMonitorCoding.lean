import ATLstarRegisterRun

/-! Instantiate the abstract register with the numbered automaton compiled
from an LTL formula. Swapping its initial number with zero implements reset. -/
namespace ATLstar.Automata.Numbered
open Formula FineTypes
variable {n p : Nat}
variable (N : Numbered (BitVec p))
abbrev Idx := Fin (N.extra+1)

private def swapZero (i : N.Idx) : N.Idx :=
  if i=N.initial then 0 else if i=0 then N.initial else i

private theorem swap_twice (i : N.Idx) : N.swapZero (N.swapZero i)=i := by
  unfold swapZero
  grind

def bits (base : Nat) := List.range' base (N.extra+1)

def encodeState (base : Nat) (i : N.Idx) : BitVec (N.bits base).length :=
  BitVec.ofNat _ (N.swapZero i).val

def decodeState (base : Nat) (b : BitVec (N.bits base).length) : N.Idx :=
  if h : b.toNat<N.extra+1 then N.swapZero ⟨b.toNat,h⟩ else N.initial

theorem decode_encode (base) (i : N.Idx) : N.decodeState base (N.encodeState base i)=i := by
  have bound := (N.swapZero i).isLt
  have fit : (N.swapZero i).val < 2^(N.bits base).length := by
    simp only [bits,List.length_range']
    exact Nat.lt_trans bound (Nat.lt_two_pow_self)
  simp only [decodeState,encodeState,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,dite_eq_left bound]
  exact N.swap_twice i

theorem decode_zero (base) : N.decodeState base 0=N.initial := by
  simp [decodeState,swapZero]

def names (base : Nat) := List.range p ++ N.bits base

noncomputable def viewBits (names sub : List Nat) (a : BitVec names.length) : BitVec sub.length :=
  reading sub (n:=0) (fun f => match f with
    | atom j => a.getLsbD (names.idxOf j)=true
    | _ => False)

theorem view_correct {names sub : List Nat} (incl : ∀ j∈sub,j∈names) (v : Formula n → Prop) :
    viewBits names sub (reading names v)=reading sub v := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  let i : Fin sub.length := ⟨j,hj⟩
  have left := read_bit sub (n:=0) (fun f => match f with
    | atom k => (reading names v).getLsbD (names.idxOf k)=true
    | _ => False) i
  exact Bool.eq_iff_iff.mpr (left.trans ((read_name v (incl sub[i] (List.getElem_mem hj))).trans
    (read_bit sub v i).symm))

noncomputable def inputCode (base) (a : BitVec (N.names base).length) : BitVec p :=
  (viewBits (N.names base) (List.range p) a).cast (by simp)

noncomputable def currentCode (base) (a : BitVec (N.names base).length) :=
  N.decodeState base (viewBits (N.names base) (N.bits base) a)

noncomputable def register (base : Nat) : Register N.Idx where
  names := N.names base
  bits := N.bits base
  distinct := List.nodup_range'
  encode := N.encodeState base
  decode := N.decodeState base
  restore := N.decode_encode base
  change := fun a => N.step (N.currentCode base a) (N.inputCode base a)

variable (base : Nat)

theorem current_read (v : Formula n → Prop) :
    N.currentCode base (reading (N.names base) v)=N.decodeState base (reading (N.bits base) v) := by
  unfold currentCode
  exact congrArg _ (view_correct (names:=N.names base) (sub:=N.bits base) (fun _ hj => List.mem_append_right _ hj) v)

theorem input_bit (v : Formula n → Prop) (j : Nat) (hj : j<p) :
    (N.inputCode base (reading (N.names base) v)).getLsbD j=true ↔ v (atom j) := by
  unfold inputCode
  rw [view_correct (names:=N.names base) (sub:=List.range p) (fun _ hk => List.mem_append_left _ hk) v]
  simp only [BitVec.getLsbD_cast]
  let i : Fin (List.range p).length := ⟨j,by simpa using hj⟩
  have h := read_bit (List.range p) v i
  change _ ↔ v (atom ((List.range p)[j]'i.isLt)) at h
  simpa only [List.getElem_range] using h

theorem names_distinct (separate : p≤base) : (N.names base).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range,List.nodup_range',?_⟩
  intro a ha b hb eq
  have lo := (List.mem_range'_1.mp hb).1
  have hi := List.mem_range.mp ha
  omega

end ATLstar.Automata.Numbered
