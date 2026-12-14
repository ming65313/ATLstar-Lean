import ATLstarOpt.Search

namespace ATLstar.Opt
open Formula StrategicGoal Automata
variable {n m : Nat}
local notation "F" => Formula n

/-- Atomic leaves of the linear skeleton include whole strategic tests.
Count distinct X and U subterms after expanding all Boolean abbreviations. -/
def basis : F → List F
  | .atom p => [atom p]
  | .can c a => [can c a]
  | .bot => []
  | .neg a => basis a
  | .conj a b => basis a ++ basis b
  | .nextTime a => nextTime a :: basis a
  | .untilF a b => untilF a b :: (basis a ++ basis b)

def rank (a : F) := (Ordered.uniq (basis a)).length
def extra (pool : List F) (a : F) := ((basis a).filter fun f => !(pool.contains f)).length

theorem rank_le (pool : List F) (a : F) : rank a ≤ pool.length + extra pool a := by
  let xs := (basis a).filter (fun f => !(pool.contains f))
  change _ ≤ pool.length + xs.length
  rw [← List.length_append]
  apply (Ordered.nodup_uniq _).length_le_of_subset
  intro f h
  by_cases e : f ∈ pool
  · exact List.mem_append_left _ e
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨Ordered.mem_uniq.mp h,by simp [e]⟩)

variable (P : List (Formula n))
@[simp] theorem ex_top : extra P top=0 := rfl
@[simp] theorem ex_bot : extra P bot=0 := rfl
@[simp] theorem ex_neg (a : F) : extra P (neg a)=extra P a := rfl
@[simp] theorem ex_pair (a b : F) : extra P (conj a b)=extra P a+extra P b := by
  simp [extra,basis]
@[simp] theorem ex_imp (a b : F) : extra P (imp a b)=extra P a+extra P b := ex_pair P a (neg b)
@[simp] theorem ex_or (a b : F) : extra P (disj a b)=extra P a+extra P b := ex_pair P (neg a) (neg b)
theorem ex_X (a : F) : extra P (nextTime a) ≤ extra P a+1 := by
  simp only [extra,basis,List.filter_cons]; split <;> simp
theorem ex_G (a : F) : extra P (always a) ≤ extra P a+1 := by
  simp only [extra,always,eventually,top,basis,List.nil_append,List.filter_cons]; split <;> simp

theorem ex_and (xs : List F) (b : Nat) (h : ∀ f ∈ xs, extra P f ≤ b) :
    extra P (andList xs) ≤ xs.length*b := by
  induction xs with
  | nil => simp [andList]
  | cons a xs ih =>
    have ha := h a (by simp)
    have rest := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    cases xs with
    | nil => simpa [andList] using ha
    | cons c cs =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans (Nat.le_of_eq (ex_pair P a (andList (c::cs)))) (Nat.add_le_add ha rest)

theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (b : Nat)
    (h : ∀ a ∈ xs, (f a).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b)]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

def nodes : F → Nat
  | .atom _ | .bot => 1
  | .neg a | .nextTime a | .can _ a => nodes a+1
  | .conj a b | .untilF a b => nodes a+nodes b+1

theorem counts (a : F) : (basis a).length ≤ nodes a ∧ (inputs a).length ≤ nodes a ∧
    (slots a).length ≤ 2*nodes a := by
  induction a <;> simp only [basis,inputs,slots,nodes,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem ex_nodes (a : F) : extra P a ≤ nodes a :=
  Nat.le_trans (List.length_filter_le _ _) (counts a).1

theorem ex_input (a : F) (mem : a ∈ P) (b : F) (h : a ∈ inputs b) : extra P a=0 := by
  induction b with
  | bot => cases h
  | atom | can =>
    simp only [inputs,List.mem_singleton] at h
    subst a; simp [extra,basis,mem]
  | neg _ ih | nextTime _ ih => exact ih h
  | conj _ _ ia ib | untilF _ _ ia ib => exact (List.mem_append.mp h).elim ia ib

namespace Problem
variable (T : Problem n m) (D : Machine T.X (Y n m)) (g : D.Q → T.X → Y n m)
def leaves := T.pool ++ T.cells D
theorem ex_cell (p) (h : p ∈ T.names D) : extra (T.leaves D) (atom p)=0 := by
  simp [extra,basis,leaves,cells,h]

theorem ex_table (test) : extra (T.leaves D) (table T.pool (T.cells D) test)=0 := by
  apply table_ok (P:=fun f => extra (T.leaves D) f=0) rfl (fun _ h => h)
    (fun a b ha hb => by simp [ha,hb])
  · intro a h
    have mem := List.mem_append_left (T.cells D) h
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp h
    exact ex_input _ a mem b hb
  · intro _ h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact T.ex_cell D _ hp

theorem comp_rank : rank (comp (T.requests D g)) ≤ T.pool.length+(T.names D).length := by
  let R := T.requests D g
  let P := T.leaves D
  have s (i) : extra P (R i).start=0 := T.ex_table D _
  have c (i) : extra P (R i).cont=0 := T.ex_table D _
  have e : extra P (comp R)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (ex_and P _ 0 _)
    · simp
    · intro _ h
      rcases List.mem_append.mp h with mem|mem
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        simp [s,c]
      · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        simp [Request.active,s,c]
  have b := rank_le P (comp R)
  rw [e,Nat.add_zero] at b
  simpa only [P,leaves,cells,List.length_append,List.length_map] using b

theorem linear_rank : extra (T.leaves D) (linearLaw (T.updates D g)) ≤ 2*(T.names D).length+1 := by
  let P := T.leaves D
  let us := T.updates D g
  have key (u) (hu : u ∈ us) : u.1 ∈ T.names D := by
    rw [← T.keys D g]; exact List.mem_map.mpr ⟨u,hu,rfl⟩
  have init : extra P (initial us) ≤ (us.map (fun u => neg (atom (n:=n) u.1))).length * 0 := by
    apply ex_and
    intro _ h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact Nat.le_of_eq (T.ex_cell D _ (key _ hu))
  have laws : extra P (andList (us.map linearBit)) ≤ (us.map linearBit).length*2 := by
    apply ex_and
    intro _ h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    have next := ex_X P (atom u.1)
    have bit : extra P (atom u.1)=0 := T.ex_cell D _ (key _ hu)
    have update : extra P u.2=0 := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact T.ex_table D _
    simp only [linearBit,iffF,ex_pair,ex_imp,update]
    omega
  have gl := ex_G P (andList (us.map linearBit))
  have len : us.length=(T.names D).length := by simp [us,updates]
  simp only [List.length_map,len,Nat.mul_zero] at init laws
  change extra P (conj (initial us) (always (andList (us.map linearBit)))) ≤ _
  rw [ex_pair]
  omega
end Problem
end ATLstar.Opt
