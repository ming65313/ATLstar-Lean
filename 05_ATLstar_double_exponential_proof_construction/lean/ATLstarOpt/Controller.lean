import ATLstarOpt.Table
namespace ATLstar.Opt
open Formula
variable {n m : Nat}
local notation "F" => Formula n
abbrev Updates (n : Nat) := List (Nat × Formula n)
def initial (us : Updates n) : F := andList (us.map fun u => neg (atom u.1))
def linearBit (u : Nat × F) := iffF u.2 (nextTime (atom u.1))
def linearLaw (us : Updates n) := conj (initial us) (always (andList (us.map linearBit)))

namespace Problem
variable (T : Problem n m) (D : Machine T.X (Y n m)) (g : D.Q → T.X → Y n m)

def base := (T.target.letters ++ T.pool.flatMap letters).foldr Nat.max 0 + 1
def names := List.range' T.base ((D.size-1).log2+1)
def cells : List F := (T.names D).map atom
abbrev Code := BitVec (T.cells D).length
def raw (q : D.Q) : T.Code D := BitVec.ofNat _ q.val
def encode (q : D.Q) := T.raw D q ^^^ T.raw D D.init
def decode (b : T.Code D) : D.Q :=
  let j := (b ^^^ T.raw D D.init).toNat
  if h : j<D.size then ⟨j,h⟩ else D.init

theorem restore (q) : T.decode D (T.encode D q)=q := by
  have bound : q.val < 2^(T.cells D).length := by
    simp only [cells,names,List.length_map,List.length_range']
    have := Nat.lt_log2_self (n:=D.size-1)
    omega
  simp only [decode,encode,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero,raw,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt bound,dite_eq_left q.isLt]

def output (i : Fin m) (b : Bool) := table T.pool (T.cells D)
  (fun x z => decide (mark T.R (g (T.decode D z) x) i b))
def requests : Family n m := fun i =>
  { T.R i with start := T.output D g i true, cont := T.output D g i false }
def update (i : Fin (T.names D).length) := table T.pool (T.cells D)
  (fun x z => (T.encode D (D.step (T.decode D z) x (g (T.decode D z) x))).getLsbD i.val)
def updates : Updates n :=
  (List.finRange (T.names D).length).map fun i => ((T.names D)[i],T.update D g i)

theorem keys : (T.updates D g).map Prod.fst=T.names D := by
  apply List.ext_getElem <;> simp [updates]

theorem fresh (p : Nat) (hp : p ∈ T.target.letters ++ T.pool.flatMap letters) : p ∉ T.names D := by
  have bound (xs : List Nat) (mem : p ∈ xs) : p ≤ xs.foldr Nat.max 0 := by
    induction xs with
    | nil => cases mem
    | cons x xs ih =>
      rcases List.mem_cons.mp mem with rfl|h
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih h) (Nat.le_max_right ..)
  exact fun h => Nat.not_le_of_lt (Nat.lt_succ_of_le (bound _ hp)) (List.mem_range'_1.mp h).1

theorem table_state (test) : (table T.pool (T.cells D) test).isState=true := by
  apply table_ok (P:=fun a => a.isState=true) rfl (fun _ h => h)
    (fun _ _ a b => Bool.and_eq_true_iff.mpr ⟨a,b⟩)
  · intro a h
    obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp h
    exact StrategicGoal.input_is_state f a hf
  · intro a h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rfl

theorem wf : formed (T.requests D g)=true :=
  List.all_eq_true.mpr (fun _ _ => Bool.and_eq_true_iff.mpr ⟨T.table_state D _,T.table_state D _⟩)

theorem checked (st : T.target.isState=true) :
    memoryClause (T.updates D g) T.target =
      some ([imp (memoryCondition (T.updates D g)) T.target],T.target) := by
  have free : avoids T.target (T.names D)=true := by
    simp [avoids]
    exact fun p h => T.fresh D p (List.mem_append_left _ h)
  have ok : (T.updates D g).all (fun u => memoryTest (T.names D) u.2)=true := by
    apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    apply table_ok (P:=fun a => memoryTest (T.names D) a=true) rfl (fun _ h => h)
      (fun _ _ a b => Bool.and_eq_true_iff.mpr ⟨a,b⟩)
    · intro a ha
      have safe : avoids a (T.names D)=true := by
        simp [avoids]
        exact fun p h => T.fresh D p (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,ha,h⟩))
      obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp ha
      have state := StrategicGoal.input_is_state f a hf
      have aux (b : F) (bs : b.isState=true) (ba : avoids b (T.names D)=true) :
          memoryTest (T.names D) b=true := by
        induction b with
        | atom | bot => rfl
        | can => exact ba
        | neg _ ih => exact ih bs ba
        | conj _ _ ia ib =>
          simp only [avoids,letters,List.all_append,Bool.and_eq_true] at ba
          exact Bool.and_eq_true_iff.mpr ⟨ia (Bool.and_eq_true_iff.mp bs).1 ba.1,ib (Bool.and_eq_true_iff.mp bs).2 ba.2⟩
        | _ => cases bs
      exact aux a state safe
    · intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      rfl
  have nd : (T.names D).Nodup := List.nodup_range'
  simp [memoryClause,keys,nd,st,free,ok]

noncomputable def current (v : Trace n) (k) := T.decode D (scan (T.cells D) v k)
noncomputable def input (v : Trace n) (k) := scan T.pool v k
noncomputable def action (v : Trace n) (k) := g (T.current D v k) (T.input v k)

theorem cell (v : Trace n) (k) (i : Fin (T.names D).length) :
    (scan (T.cells D) v k).getLsbD i.val=true ↔ lin v (atom (T.names D)[i]) k := by
  have lt : i.val < (T.cells D).length := by simp [cells]
  have h : (scan (T.cells D) v k).getLsbD i.val=true ↔ lin v (T.cells D)[i.val] k :=
    scan_bit _ v k ⟨_,lt⟩
  simpa [cells] using h

theorem run (v : Trace n) (law : lin v (linearLaw (T.updates D g)) 0) :
    D.Run (T.current D v) (T.input v) (T.action D g v) := by
  have mk (k) (z : T.Code D) (bits : ∀ i : Fin (T.names D).length,
      lin v (atom (T.names D)[i]) k ↔ z.getLsbD i.val=true) :
      scan (T.cells D) v k=z := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    let i : Fin (T.names D).length := ⟨j,by simpa [cells] using hj⟩
    exact Bool.eq_iff_iff.mpr ((T.cell D v k i).trans (bits i))
  constructor
  · have eq : scan (T.cells D) v 0=T.encode D D.init := by
      apply mk
      intro i
      have h := (lin_and ..).mp law.1 _ (List.mem_map.mpr
        ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩)
      simp only [encode,BitVec.xor_self,BitVec.getLsbD_zero,Bool.false_eq_true,iff_false]
      exact h
    exact (congrArg (T.decode D) eq).trans (T.restore D _)
  · intro k
    apply Eq.trans _ (T.restore D _)
    apply congrArg (T.decode D)
    apply mk
    intro i
    have h := (lin_and ..).mp ((lin_G ..).mp law.2 k (Nat.zero_le _)) _
      (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩)
    change lin v (iffF (T.update D g i) (nextTime (atom (T.names D)[i]))) k at h
    exact (Iff.intro ((lin_imp ..).mp h.2) ((lin_imp ..).mp h.1)).trans (table_iff ..)
end Problem
end ATLstar.Opt
