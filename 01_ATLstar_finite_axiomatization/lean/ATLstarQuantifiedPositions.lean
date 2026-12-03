import ATLstarMarkedPositions
import ATLstarProjectedRun

/-! The complete structural construction of c3: bounded first-order position
formulas, including nested quantifiers, compile to finite aperiodic Muller
tables. A closed LTL sentence needs no input tracks for position variables. -/
namespace ATLstar.Automata
open LTL

def Scoped (p z : Nat) : FO → Prop
  | .pred j x => j<p ∧ x<z
  | .lt x y | .eq x y => x<z ∧ y<z
  | .bot => True
  | .neg a => Scoped p z a
  | .conj a b => Scoped p z a ∧ Scoped p z b
  | .ex a => Scoped p (z+1) a

def insertMark {p z} (a : Alphabet p z × Bool) : Alphabet p (z+1) :=
  (a.1.1,a.1.2.concat a.2)

private theorem marked_encodes {p z} {input : Nat → Alphabet p z} {w env}
    (ok : Encodes input w env) (t) :
    Encodes (fun k => insertMark (MarkProjection.marked input t k)) w
      (fun x => match x with | 0 => t | j+1 => env j) := by
  refine ⟨ok.letters,?_⟩
  intro k x hx
  cases x with
  | zero => simp [insertMark,MarkProjection.marked,eq_comm]
  | succ x => simpa [insertMark,MarkProjection.marked] using ok.marks k x (by omega)

noncomputable def quantify {p z} (M : Table (Alphabet p (z+1))) : Table (Alphabet p z) :=
  MarkProjection.project (M.preimage insertMark)

theorem quantify_accepts {p z} (M : Table (Alphabet p (z+1))) (input : Nat → Alphabet p z) :
    (quantify M).Accepts input ↔ ∃ t, M.Accepts (fun k => insertMark (MarkProjection.marked input t k)) := by
  apply (MarkProjection.project_accepts (M.preimage insertMark) input).trans
  exact exists_congr (fun t => M.preimage_accepts insertMark (MarkProjection.marked input t))

/-- A scoped formula always yields a table, including on alphabets with no tracks. -/
noncomputable def compileFO (f : FO) (p z : Nat) (h : Scoped p z f) : Table (Alphabet p z) :=
  match f with
  | .pred j x => predTable p z j x
  | .lt x y => compareTable p z x y false
  | .eq x y => compareTable p z x y true
  | .bot => rejectTable _
  | .neg a => (compileFO a p z h).complement
  | .conj a b => (compileFO a p z h.1).product (compileFO b p z h.2)
  | .ex a => quantify (compileFO a p (z+1) h)

theorem compileFO_correct (f : FO) {p z} (h : Scoped p z f) {input : Nat → Alphabet p z}
    {w env} (ok : Encodes input w env) : (compileFO f p z h).Accepts input ↔ f.sat w env := by
  induction f generalizing z env with
  | pred j x => exact pred_correct ok h.1 h.2
  | lt x y => exact compare_correct ok h.1 h.2 false
  | eq x y => exact compare_correct ok h.1 h.2 true
  | bot => rfl
  | neg a ih => exact (Table.complement_accepts ..).trans (not_congr (ih h ok))
  | conj a b ia ib => exact (Table.product_accepts ..).trans (and_congr (ia h.1 ok) (ib h.2 ok))
  | ex a ih => exact (quantify_accepts _ input).trans (exists_congr (fun t => ih h (marked_encodes ok t)))

def letterWidth : LTL → Nat
  | .atom p => p+1
  | .bot => 0
  | .neg a | .nextTime a => letterWidth a
  | .conj a b | .untilF a b => max (letterWidth a) (letterWidth b)

theorem translate_scoped (a : LTL) {p z x} (letters : letterWidth a ≤ p) (pos : x<z) :
    Scoped p z (a.translate x) := by
  induction a generalizing z x with
  | atom j => exact ⟨by change j+1≤p at letters; omega,pos⟩
  | bot => trivial
  | neg a ih => exact ih letters pos
  | conj a b ia ib =>
    exact ⟨ia (Nat.le_trans (Nat.le_max_left ..) letters) pos,
      ib (Nat.le_trans (Nat.le_max_right ..) letters) pos⟩
  | nextTime a ih =>
    exact ⟨⟨by omega,by omega⟩,⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,ih letters (by omega)⟩⟩
  | untilF a b ia ib =>
    exact ⟨⟨by omega,by omega⟩,⟨ib (Nat.le_trans (Nat.le_max_right ..) letters) (by omega),
      ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,ia (Nat.le_trans (Nat.le_max_left ..) letters) (by omega)⟩⟩⟩

theorem sentence_scoped (a : LTL) {p} (h : letterWidth a ≤ p) : Scoped p 0 a.sentence :=
  ⟨⟨by decide,by decide⟩,translate_scoped a h (by decide : 0<1)⟩

/-- The state before position zero is the initial state. -/
noncomputable def ltlTable (a : LTL) (p : Nat) (h : letterWidth a ≤ p) : Table (BitVec p) :=
  (compileFO a.sentence p 0 (sentence_scoped a h)).preimage (fun b => (b,0))

theorem ltlTable_correct (a : LTL) {p} (h : letterWidth a ≤ p) (input : Nat → BitVec p)
    (w : Word) (letters : ∀ t j, j<p → ((input t).getLsbD j=true ↔ w t j)) :
    (ltlTable a p h).Accepts input ↔ a.holds w 0 := by
  let env := fun (_ : Nat) => 0
  have ok : Encodes (fun t => (input t, (0 : BitVec 0))) w env := ⟨letters,by intro k x hx; omega⟩
  exact (Table.preimage_accepts ..).trans ((compileFO_correct _ _ ok).trans (sentence_correct ..))

end ATLstar.Automata
