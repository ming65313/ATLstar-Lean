import ATLstarMuller

/-! Marked inputs for the position logic of c3-3. A variable has one mark on
a legal word. Equality and order are decided at the first mark of either
variable; a letter predicate is read at its variable's mark. -/
namespace ATLstar.Automata
open LTL
variable {A : Type}

private def remember (test : A → Option Bool) : Option Bool → A → Option Bool
  | some b,_ => some b
  | none,a => test a

private theorem fixed (test : A → Option Bool) (xs : List A) (b : Bool) :
    xs.foldl (remember test) (some b)=some b := by
  induction xs with | nil => rfl | cons _ xs ih => exact ih

def firstMark (test : A → Option Bool) : Table A where
  State := Option Bool
  states := [none,some false,some true]
  full := fun q => by cases q with
                      | none => simp
                      | some b => cases b <;> simp
  initial := none
  step := remember test
  accept := fun U => U (some true)
  stable := by
    intro u _
    refine ⟨1,by decide,fun q => ?_⟩
    change u.foldl (remember test) q = u.foldl (remember test) (u.foldl (remember test) q)
    cases q with
    | some b => simp only [fixed]
    | none =>
      cases eq : u.foldl (remember test) none with
      | none => exact eq.symm
      | some b => exact (fixed ..).symm

theorem firstMark_correct (test : A → Option Bool) (w : Nat → A) (t : Nat) (b : Bool)
    (before : ∀ j, j<t → test (w j)=none) (hit : test (w t)=some b) :
    (firstMark test).Accepts w ↔ b=true := by
  let M := firstMark test
  let r := M.runFrom none w
  have idle (j : Nat) (hj : j≤t) : r j=none := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change remember test (r j) (w j)=none
      rw [ih (by omega)]
      exact before j (by omega)
  have keep (l : Nat) : r (t+1+l)=some b := by
    induction l with
    | zero =>
      change remember test (r t) (w t)=some b
      rw [idle t (Nat.le_refl _)]
      exact hit
    | succ l ih =>
      change remember test (r (t+1+l)) (w (t+1+l))=some b
      rw [ih]
      rfl
  change Inf r (some true) ↔ b=true
  constructor
  · intro h
    obtain ⟨j,hj,eq⟩ := h (t+1)
    have same := keep (j-(t+1))
    rw [show t+1+(j-(t+1))=j by omega,eq] at same
    exact (Option.some.inj same).symm
  · intro eq k
    exact ⟨t+1+k,by omega,eq ▸ keep k⟩

abbrev Alphabet (p z : Nat) := BitVec p × BitVec z

structure Encodes {p z} (input : Nat → Alphabet p z) (w : Word) (env : Nat → Nat) : Prop where
  letters : ∀ k j, j<p → ((input k).1.getLsbD j = true ↔ w k j)
  marks : ∀ k x, x<z → ((input k).2.getLsbD x = true ↔ env x=k)

/-- Every valuation of the free position variables gives a legal marked word. -/
private noncomputable def bits {k} (f : Fin k → Prop) : BitVec k := by
  classical
  exact (BitVec.ofBoolListLE (List.ofFn (fun i => decide (f i)))).cast (by simp)

private theorem bits_at {k} (f : Fin k → Prop) (i : Fin k) : (bits f).getLsbD i.val=true ↔ f i := by
  classical
  simp only [bits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [i.isLt]

noncomputable def encode (p z : Nat) (w : Word) (env : Nat → Nat) (k : Nat) : Alphabet p z :=
  (bits (fun i => w k i.val),bits (fun i => env i.val=k))

theorem encode_legal (p z : Nat) (w : Word) (env : Nat → Nat) : Encodes (encode p z w env) w env :=
  ⟨fun k j hj => bits_at (fun i : Fin p => w k i.val) ⟨j,hj⟩,
   fun k x hx => bits_at (fun i : Fin z => env i.val=k) ⟨x,hx⟩⟩

private theorem bit_decide {b : Bool} {P : Prop} [Decidable P] (h : b=true ↔ P) : b=decide P := by
  by_cases yes : P <;> cases b <;> simp_all

def predTable (p z j x : Nat) : Table (Alphabet p z) :=
  firstMark (fun a => if a.2.getLsbD x then some (a.1.getLsbD j) else none)

theorem pred_correct {p z j x} {input : Nat → Alphabet p z} {w env}
    (ok : Encodes input w env) (hj : j<p) (hx : x<z) :
    (predTable p z j x).Accepts input ↔ (FO.pred j x).sat w env := by
  classical
  apply Iff.trans (firstMark_correct _ input (env x) ((input (env x)).1.getLsbD j) ?_ ?_) (ok.letters _ j hj)
  · intro k hk
    simp [bit_decide (ok.marks k x hx),show env x≠k by omega]
  · simp [bit_decide (ok.marks (env x) x hx)]

/-- Both tracks may name the same variable. A simultaneous first mark then
makes equality true and strict order false. -/
def compareTable (p z x y : Nat) (equality : Bool) : Table (Alphabet p z) :=
  firstMark (fun a =>
    let l := a.2.getLsbD x
    let r := a.2.getLsbD y
    if l || r then some (if equality then l && r else l && !r) else none)

theorem compare_correct {p z x y} {input : Nat → Alphabet p z} {w env}
    (ok : Encodes input w env) (hx : x<z) (hy : y<z) (equality : Bool) :
    (compareTable p z x y equality).Accepts input ↔
      (if equality then env x=env y else env x<env y) := by
  let t := min (env x) (env y)
  let result := if equality then decide (env x=env y) else decide (env x<env y)
  apply Iff.trans (firstMark_correct _ input t result ?_ ?_) ?_
  · intro k hk
    simp [bit_decide (ok.marks k x hx),bit_decide (ok.marks k y hy),
      show env x≠k by dsimp [t] at hk; omega,show env y≠k by dsimp [t] at hk; omega]
  · rw [bit_decide (ok.marks t x hx),bit_decide (ok.marks t y hy)]
    by_cases lt : env x<env y
    · have tx : t=env x := Nat.min_eq_left (by omega)
      cases equality <;> simp [tx,result,lt,show env x≠env y by omega,show env y≠env x by omega]
    · have ty : t=env y := Nat.min_eq_right (by omega)
      by_cases eq : env x=env y <;> cases equality <;> simp [ty,result,lt,eq]
  · cases equality <;> simp [result]

def rejectTable (A : Type) : Table A where
  State := Unit
  states := [()]
  full := fun _ => by simp
  initial := ()
  step := fun _ _ => ()
  accept := fun _ => False
  stable := fun _ _ => ⟨1,by decide,fun _ => Subsingleton.elim _ _⟩

/-- Compile a quantifier-free matrix at fixed finite alphabet widths. An
out-of-range symbol or a quantifier is rejected by this stage. -/
def compileMatrix (p z : Nat) : FO → Option (Table (Alphabet p z))
  | .pred j x => if j<p ∧ x<z then some (predTable p z j x) else none
  | .lt x y => if x<z ∧ y<z then some (compareTable p z x y false) else none
  | .eq x y => if x<z ∧ y<z then some (compareTable p z x y true) else none
  | .bot => some (rejectTable _)
  | .neg a => return (← compileMatrix p z a).complement
  | .conj a b => return (← compileMatrix p z a).product (← compileMatrix p z b)
  | .ex _ => none

theorem compileMatrix_correct {p z} (f : FO) {M : Table (Alphabet p z)}
    (built : compileMatrix p z f=some M) {input : Nat → Alphabet p z} {w env}
    (ok : Encodes input w env) : M.Accepts input ↔ f.sat w env := by
  induction f generalizing M with
  | pred j x =>
    simp only [compileMatrix] at built
    split at built <;> try contradiction
    rename_i bounds
    cases built
    exact pred_correct ok bounds.1 bounds.2
  | lt x y | eq x y =>
    simp only [compileMatrix] at built
    split at built <;> try contradiction
    rename_i bounds
    cases built
    first | exact compare_correct ok bounds.1 bounds.2 false | exact compare_correct ok bounds.1 bounds.2 true
  | bot => cases built; rfl
  | neg a ih =>
    cases h : compileMatrix p z a with
    | none => simp [compileMatrix,h] at built
    | some m =>
      simp [compileMatrix,h] at built
      subst M
      exact m.complement_accepts _ |>.trans (not_congr (ih h))
  | conj a b ia ib =>
    cases h : compileMatrix p z a with
    | none => simp [compileMatrix,h] at built
    | some m =>
      cases g : compileMatrix p z b with
      | none => simp [compileMatrix,h,g] at built
      | some t =>
        simp [compileMatrix,h,g] at built
        subst M
        exact (m.product_accepts t input).trans (and_congr (ia h) (ib g))
  | ex => cases built

def MatrixOver (p z : Nat) : FO → Prop
  | .pred j x => j<p ∧ x<z
  | .lt x y | .eq x y => x<z ∧ y<z
  | .bot => True
  | .neg a => MatrixOver p z a
  | .conj a b => MatrixOver p z a ∧ MatrixOver p z b
  | .ex _ => False

theorem compileMatrix_total {p z} (f : FO) (h : MatrixOver p z f) :
    ∃ M, compileMatrix p z f=some M := by
  induction f with
  | pred j x => exact ⟨predTable p z j x,by simp [compileMatrix,show j<p ∧ x<z from h]⟩
  | lt x y => exact ⟨compareTable p z x y false,by simp [compileMatrix,show x<z ∧ y<z from h]⟩
  | eq x y => exact ⟨compareTable p z x y true,by simp [compileMatrix,show x<z ∧ y<z from h]⟩
  | bot => exact ⟨_,rfl⟩
  | neg a ih =>
    obtain ⟨m,hm⟩ := ih h
    exact ⟨m.complement,by simp [compileMatrix,hm]⟩
  | conj a b ia ib =>
    obtain ⟨m,hm⟩ := ia h.1
    obtain ⟨r,hr⟩ := ib h.2
    exact ⟨m.product r,by simp [compileMatrix,hm,hr]⟩
  | ex => exact h.elim

theorem matrix_table {p z} (f : FO) (h : MatrixOver p z f) :
    ∃ M : Table (Alphabet p z), compileMatrix p z f=some M ∧
      ∀ w env, M.Accepts (encode p z w env) ↔ f.sat w env := by
  obtain ⟨M,built⟩ := compileMatrix_total f h
  exact ⟨M,built,fun w env => compileMatrix_correct f built (encode_legal p z w env)⟩

end ATLstar.Automata
