import ATLstarOpt.Basis
namespace ATLstar.Opt
open Formula StrategicGoal
variable {n m : Nat}
local notation "F" => Formula n

theorem and_cost (xs : List F) (cost : F → Nat) (zero : cost top=0)
    (pair : ∀ a b, cost (conj a b)=cost a+cost b)
    (b : Nat) (h : ∀ f ∈ xs, cost f ≤ b) : cost (andList xs) ≤ xs.length*b := by
  induction xs with
  | nil => simp [andList,zero]
  | cons a xs ih =>
    have ha := h a (by simp)
    have rest := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    cases xs with
    | nil => simpa [andList] using ha
    | cons c cs =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans (Nat.le_of_eq (pair _ _)) (Nat.add_le_add ha rest)

theorem sub_nodes (a : F) (r : Request n) (h : r ∈ slots a) : nodes r.goal ≤ nodes a := by
  induction a with
  | atom | bot => cases h
  | can c a ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp [nodes]
    rcases List.mem_cons.mp h with rfl|h
    · simp [nodes]
    · exact Nat.le_succ_of_le (ih h)
  | neg a ih | nextTime a ih => exact Nat.le_succ_of_le (ih h)
  | conj a b ia ib | untilF a b ia ib =>
    simp only [nodes]
    rcases List.mem_append.mp h with p|p
    · have := ia p; omega
    · have := ib p; omega

theorem universal_size (r : Request n) :
    (inputs (universal r)).length ≤ nodes r.goal+1 ∧
    (basis (universal r)).length ≤ nodes r.goal+1 := by
  have := counts r.goal
  unfold universal
  split <;> split <;> simp only [imp,top,inputs,basis,List.length_append,List.length_singleton,List.length_nil] <;> omega

namespace Problem
variable (T : Problem n m) (D : Machine T.X (Y n m)) (g : D.Q → T.X → Y n m)
def small := ∀ i, nodes (T.R i).goal ≤ nodes T.target
theorem universal_cost (h : T.small) :
    (inputs T.U).length ≤ m*(nodes T.target+1) ∧ (basis T.U).length ≤ m*(nodes T.target+1) := by
  have len : ((List.finRange m).map fun i => universal (T.R i)).length=m := by simp
  constructor
  · apply Nat.le_trans (and_cost _ (fun a => (inputs a).length) rfl
      (fun _ _ => List.length_append) (nodes T.target+1) _) (Nat.le_of_eq (congrArg (· * _) len))
    intro _ mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_trans (universal_size _).1 (Nat.add_le_add_right (h i) 1)
  · apply Nat.le_trans (and_cost _ (fun a => (basis a).length) rfl
      (fun _ _ => List.length_append) (nodes T.target+1) _) (Nat.le_of_eq (congrArg (· * _) len))
    intro _ mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_trans (universal_size _).2 (Nat.add_le_add_right (h i) 1)

theorem pool_bound (h : T.small) :
    T.pool.length ≤ nodes T.target+2*(m*(nodes T.target+1)) := by
  let fs := fun i => [(T.R i).trigger,(T.R i).signed (T.R i).goal]
  have b := flat_bound (List.finRange m) (fun i => (fs i).flatMap inputs) (nodes T.target+1) (by
    intro i _
    have gSize := (counts (T.R i).goal).2.1
    have sub := h i
    simp only [fs,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,Request.trigger,Request.signed]
    split <;> simp only [inputs,List.length_singleton] <;> omega)
  rw [List.length_finRange] at b
  have cu := (T.universal_cost h).1
  have ca := (counts T.target).2.1
  change ((T.target::T.U::(List.finRange m).flatMap fs).flatMap inputs).length ≤ _
  simp only [List.flatMap_cons,List.length_append,List.flatMap_assoc]
  omega

def Xi := imp (linearLaw (T.updates D g))
  (imp (conj (always (body (T.requests D g))) (always T.U)) T.target)

theorem body_bound (h : T.small) :
    extra (T.leaves D) (body (T.requests D g)) ≤ m*(nodes T.target+3) := by
  let P := T.leaves D
  let R := T.requests D g
  apply Nat.le_trans (ex_and _ _ (nodes T.target+3) _) (by simp)
  intro _ mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have b : extra P (R i).trigger ≤ 1 := by
    unfold Request.trigger Request.signed
    split <;> exact List.length_filter_le _ _
  have a : extra P ((R i).signed (R i).goal) ≤ nodes T.target := by
    unfold Request.signed
    split <;> exact Nat.le_trans (ex_nodes _ (T.R i).goal) (h i)
  have s : extra P (R i).start=0 := T.ex_table D _
  have c : extra P (R i).cont=0 := T.ex_table D _
  have x := ex_X P (always (R i).cont)
  have z := ex_G P (R i).cont
  change extra P (R i).obligation ≤ _
  simp only [Request.obligation,ex_imp,ex_pair]
  omega

theorem xi_bound (h : T.small) :
    rank (T.Xi D g) ≤ 2*nodes T.target + 4*(m*(nodes T.target+3)) + 3*(T.names D).length + 3 := by
  let P := T.leaves D
  have pool := T.pool_bound h
  have count : P.length=T.pool.length+(T.names D).length := by simp [P,leaves,cells]
  have target := ex_nodes P T.target
  have u : extra P T.U ≤ m*(nodes T.target+1) :=
    Nat.le_trans (List.length_filter_le _ _) (T.universal_cost h).2
  have b := T.body_bound D g h
  have mem := T.linear_rank D g
  have z := ex_G P (body (T.requests D g))
  have au := ex_G P T.U
  have le := Nat.mul_le_mul_left m (show nodes T.target+1 ≤ nodes T.target+3 by omega)
  apply Nat.le_trans (rank_le P _)
  simp only [Xi,ex_imp,ex_pair]
  unfold P at *
  omega

theorem memory_bound (b : Nat) (size : D.size ≤ 2^(2^b)) : (T.names D).length ≤ 2^b := by
  rw [names,List.length_range']
  by_cases z : D.size-1=0
  · simp only [z,Nat.log2_zero]; exact Nat.two_pow_pos _
  · exact (Nat.log2_lt z).mpr (by have := D.init.isLt; omega)
end Problem

def overhead (l : Nat) := 2*l + 4*(2*l*(l+3)) + 3

theorem type_count (a : Formula n) (D : Machine (task a).X (Joint n (slots (allPaths a)).length))
    (g : D.Q → (task a).X → Joint n (slots (allPaths a)).length)
    (b : Nat) (size : D.size ≤ 2^(2^b)) :
    2^rank ((task a).Xi D g) ≤ 2^(2^(overhead (nodes (allPaths a))+b+2)) := by
  let T := task a
  let l := nodes (allPaths a)
  have small : T.small := fun i => sub_nodes (allPaths a) _ (List.getElem_mem i.isLt)
  have slotsLe := Nat.mul_le_mul_right (l+3) (counts (allPaths a)).2.2
  have upper : rank (T.Xi D g) ≤ overhead l + 3*2^b := by
    have h := T.xi_bound D g small
    have r := T.memory_bound D b size
    unfold overhead
    change rank (T.Xi D g) ≤ 2*l+4*((slots (allPaths a)).length*(l+3))+3*(T.names D).length+3 at h
    unfold l at *
    omega
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans upper
  have p := Nat.lt_two_pow_self (n:=overhead l)
  have u := Nat.pow_le_pow_right (n:=2) (by decide) (show overhead l ≤ overhead l+b by omega)
  have v := Nat.pow_le_pow_right (n:=2) (by decide) (show b ≤ overhead l+b by omega)
  change overhead l + 3*2^b ≤ 2^(overhead l+b+2)
  rw [Nat.pow_add _ _ 2]
  omega

end ATLstar.Opt
