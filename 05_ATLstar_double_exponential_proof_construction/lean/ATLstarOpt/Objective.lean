import ATLstarOpt.Game
import ATLstarOpt.Voting
import ATLstarStrategicSubformulas
namespace ATLstar.Opt
open Formula StrategicGoal
variable {n m : Nat}
local notation "F" => Formula n

def slots : F → List (Request n)
  | .atom _ | .bot => []
  | .neg a | .nextTime a => slots a
  | .conj a b | .untilF a b => slots a ++ slots b
  | .can c a => ⟨c,true,a,bot,bot⟩ :: ⟨c,false,a,bot,bot⟩ :: slots a

def universal (r : Request n) : F :=
  if r.pos then
    if r.C=0 then imp (can r.C r.goal) r.goal else top
  else if r.C= ~~~0 then imp (neg (can r.C r.goal)) (neg r.goal) else top

structure Problem (n m : Nat) where
  target : Formula n
  R : Family n m
  cover : ∀ r ∈ slots target, ∃ i, R i=r

namespace Problem
variable (T : Problem n m)
def U := andList ((List.finRange m).map fun i => universal (T.R i))
def tests := T.target :: T.U :: (List.finRange m).flatMap fun i =>
  [(T.R i).trigger,(T.R i).signed (T.R i).goal]
def pool := T.tests.flatMap inputs
abbrev X := BitVec T.pool.length
abbrev Y (n m : Nat) := Joint n m
def read (x : T.X) (f : F) := x.getLsbD (T.pool.idxOf f)=true
def report (x : Nat → T.X) : Trace n := fun k => T.read (x k)

def goal (x : Nat → T.X) (y : Nat → Y n m) :=
  ¬ lin (T.report x) T.target 0 ∧
  (∀ k, lin (T.report x) T.U k) ∧
  ∀ k i, lin (T.report x) (T.R i).trigger k →
    mark T.R (y k) i true → (∀ j, k+1≤j → mark T.R (y j) i false) →
    lin (T.report x) ((T.R i).signed (T.R i).goal) k

def tag (i : Fin m) (b : Bool) := T.pool.length + 2*i.val + b.toNat
def label (x : T.X) (y : Y n m) (p : Nat) : Prop :=
  if p<T.pool.length then x.getLsbD p=true else ∃ i b, p=T.tag i b ∧ mark T.R y i b

theorem label_tag (x y i b) : T.label x y (T.tag i b) ↔ mark T.R y i b := by
  unfold label
  rw [ite_eq_right (by unfold tag; omega)]
  constructor
  · rintro ⟨j,c,e,h⟩
    have eq : i=j ∧ b=c := by unfold tag at e; cases b <;> cases c <;> simp at * <;> omega
    exact eq.1.symm ▸ eq.2.symm ▸ h
  · exact fun h => ⟨i,b,rfl,h⟩

open Linear.Connective in
def clauseL (i : Fin m) : LTL :=
  let r := T.R i
  Linear.Connective.imp (.conj (skeleton T.pool r.trigger)
    (.conj (.atom (T.tag i true)) (.nextTime (Linear.Connective.always (.atom (T.tag i false))))))
    (skeleton T.pool (r.signed r.goal))

def allL : List LTL → LTL
  | [] => Linear.Connective.top
  | a::as => .conj a (allL as)

theorem holds_all (w : LTL.Word) (fs : List LTL) (k) :
    (allL fs).holds w k ↔ ∀ f ∈ fs, f.holds w k := by
  induction fs with
  | nil => simp [allL,Linear.Connective.top,LTL.holds]
  | cons f fs ih => rw [List.forall_mem_cons]; exact and_congr Iff.rfl ih

theorem holds_G (w : LTL.Word) (a : LTL) (k) :
    (Linear.Connective.always a).holds w k ↔ ∀ j,k≤j → a.holds w j := by
  simp [Linear.Connective.always,Linear.Connective.eventually,Linear.Connective.top,LTL.holds]

def objective : LTL := .conj (.neg (skeleton T.pool T.target))
  (.conj (Linear.Connective.always (skeleton T.pool T.U))
    (Linear.Connective.always (allL ((List.finRange m).map T.clauseL))))

theorem specification (x y) :
    T.objective.holds (fun k => T.label (x k) (y k)) 0 ↔ T.goal x y := by
  let w := fun k => T.label (x k) (y k)
  have convert (a : F) (mem : a ∈ T.tests) (k) :
      (skeleton T.pool a).holds w k ↔ lin (T.report x) a k := by
    apply skeleton_lin
    intro j f hf
    have lt := List.idxOf_lt_length_of_mem (show f∈T.pool from List.mem_flatMap.mpr ⟨a,mem,hf⟩)
    exact iff_of_eq (ite_eq_left lt)
  have clause (i : Fin m) (k) : (T.clauseL i).holds w k ↔
      (lin (T.report x) (T.R i).trigger k → mark T.R (y k) i true →
       (∀ j, k+1≤j → mark T.R (y j) i false) →
       lin (T.report x) ((T.R i).signed (T.R i).goal) k) := by
    have mem (f) (hf : f ∈ [(T.R i).trigger,(T.R i).signed (T.R i).goal]) : f ∈ T.tests :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hf⟩))
    simp only [clauseL,Linear.Connective.imp,LTL.holds,holds_G,
      convert _ (mem _ (List.mem_cons_self ..)),convert _ (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))]
    simp only [w,label_tag]
    grind
  change T.objective.holds w 0 ↔ _
  simp only [objective,LTL.holds,holds_G,holds_all,List.forall_mem_map,List.mem_finRange,
    Nat.zero_le,forall_const,clause,convert T.target (by simp [tests]),convert T.U (by simp [tests]),goal]

theorem determined : ∃ D : Machine T.X (Y n m), D.First T.goal ∨ D.Second T.goal :=
  synthesis T.objective T.label T.goal T.specification

end Problem
end ATLstar.Opt
