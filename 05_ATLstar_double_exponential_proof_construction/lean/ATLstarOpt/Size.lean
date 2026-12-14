import ATLstarOpt.Bounds
namespace ATLstar.Opt
open Formula FineTypes StrategicGoal
variable {n m : Nat}
local notation "F" => Formula n

theorem list_sizes (fs : List F) (b : Nat) (ok : ∀ a ∈ fs, nodes a ≤ b) :
    nodes (andList fs) ≤ 2 + fs.length*(b+1) ∧ nodes (orList fs) ≤ 2 + fs.length*(b+4) := by
  induction fs with
  | nil => simp [andList,orList,top,nodes]
  | cons f fs ih =>
    have first := ok f (by simp)
    have rest := ih fun a h => ok _ (List.mem_cons_of_mem _ h)
    cases fs with
    | nil => simp [andList,orList]; omega
    | cons g gs =>
      change nodes (conj f (andList (g::gs))) ≤ _ ∧ nodes (disj f (orList (g::gs))) ≤ _
      simp only [disj,nodes,List.length_cons,Nat.succ_mul] at rest ⊢
      omega

theorem cube_size (fs : List F) (b : Nat) (ok : ∀ a ∈ fs, nodes a ≤ b) (z) :
    nodes (cube fs z) ≤ 2 + fs.length*(b+1+1) := by
  apply Nat.le_trans (list_sizes _ (b+1) _).1 (by simp)
  intro _ mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have le := ok fs[i] (List.getElem_mem _)
  split
  · omega
  · exact Nat.add_le_add_right le 1

def tableSize (p r b : Nat) :=
  2 + 2^(p+r) * ((2+p*(b+1+1))+(2+r*(b+1+1))+1+4)

theorem table_size (xs ys : List F) (b : Nat) (a : ∀ f ∈ xs, nodes f ≤ b)
    (c : ∀ f ∈ ys, nodes f ≤ b) (test) :
    nodes (table xs ys test) ≤ tableSize xs.length ys.length b := by
  classical
  unfold table
  apply Nat.le_trans (list_sizes _ ((2+xs.length*(b+1+1))+(2+ys.length*(b+1+1))+1) _).2
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    rw [Nat.pow_add]
    apply Nat.le_trans (flat_bound _ _ (2^ys.length) _)
    · simp [alphabet]
    · intro x _
      rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      simp [alphabet]
  · intro _ mem
    obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.add_le_add_right (Nat.add_le_add (cube_size xs b a x) (cube_size ys b c y)) _

theorem input_nodes (a f : F) (h : f ∈ inputs a) : nodes f ≤ nodes a := by
  induction a with
  | atom | can => simp [inputs] at h; subst f; exact Nat.le_refl _
  | bot => cases h
  | neg _ ih | nextTime _ ih => exact Nat.le_succ_of_le (ih h)
  | conj _ _ ia ib | untilF _ _ ia ib =>
    simp only [nodes]
    rcases List.mem_append.mp h with p|p
    · have := ia p; omega
    · have := ib p; omega

namespace Problem
variable (T : Problem n m) (D : Machine T.X (Y n m)) (g : D.Q → T.X → Y n m)

def testSize (l m : Nat) := l+3+(2+m*(2*l+10))

theorem u_size (h : T.small) : nodes T.U ≤ 2+m*(2*nodes T.target+10) := by
  apply Nat.le_trans (list_sizes _ (2*nodes T.target+9) _).1 (by simp)
  intro _ mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have sub := h i
  unfold universal
  split <;> split <;> simp only [imp,top,nodes] <;> omega

theorem pool_size (h : T.small) (f) (mem : f ∈ T.pool) : nodes f ≤ testSize (nodes T.target) m := by
  obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp mem
  apply Nat.le_trans (input_nodes a f hf)
  unfold testSize
  rcases List.mem_cons.mp ha with rfl|ha
  · omega
  rcases List.mem_cons.mp ha with rfl|ha
  · have := T.u_size h; omega
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  have := h i
  simp at hi
  rcases hi with rfl|rfl <;> simp only [Request.trigger,Request.signed] <;> split <;> simp [nodes] <;> omega

def cost := tableSize T.pool.length (T.names D).length (testSize (nodes T.target) m)
theorem lookup_size (h : T.small) (test) : nodes (table T.pool (T.cells D) test) ≤ T.cost D := by
  unfold cost
  have len : (T.cells D).length=(T.names D).length := by simp [cells]
  rw [← len]
  apply table_size _ _ _ (T.pool_size h)
  intro _ mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  simp only [nodes,testSize]
  omega

theorem comp_size (h : T.small) :
    nodes (comp (T.requests D g)) ≤ 2+(m+m*m)*(4*T.cost D+10+1) := by
  let R := T.requests D g
  have s (i) : nodes (R i).start ≤ T.cost D := T.lookup_size D h _
  have c (i) : nodes (R i).cont ≤ T.cost D := T.lookup_size D h _
  apply Nat.le_trans (list_sizes _ (4*T.cost D+10) _).1
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    rw [List.length_append]
    apply Nat.add_le_add (by simp)
    apply Nat.le_trans (flat_bound _ _ m _) (by simp)
    intro i _
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · intro _ mem
    rcases List.mem_append.mp mem with e|e
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
      have := s i; have := c i
      unfold R at *; simp only [nodes]; omega
    · obtain ⟨i,_,e⟩ := List.mem_flatMap.mp e
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
      have := s i; have := c i; have := s j; have := c j
      unfold R at *; simp only [Request.active,disj,nodes]; omega

theorem xi_size (h : T.small) : nodes (T.Xi D g) ≤
    40 + (T.names D).length*(2*T.cost D+16) +
    m*(2*nodes T.target+2*T.cost D+20) + testSize (nodes T.target) m + nodes T.target := by
  let us := T.updates D g
  let R := T.requests D g
  have len : us.length=(T.names D).length := by simp [us,updates]
  have init : nodes (initial us) ≤ 2+(T.names D).length*3 := by
    apply Nat.le_trans (list_sizes _ 2 _).1 (by simp [len])
    intro _ mem; obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; exact Nat.le_refl _
  have law : nodes (andList (us.map linearBit)) ≤ 2+(T.names D).length*(2*T.cost D+12+1) := by
    apply Nat.le_trans (list_sizes _ (2*T.cost D+12) _).1 (by simp [len])
    intro _ mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    have bound : nodes u.2 ≤ T.cost D := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact T.lookup_size D h _
    simp only [linearBit,iffF,imp,nodes]; omega
  have z : nodes (body R) ≤ 2+m*(2*nodes T.target+2*T.cost D+19+1) := by
    apply Nat.le_trans (list_sizes _ (2*nodes T.target+2*T.cost D+19) _).1 (by simp)
    intro _ mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    have s : nodes (R i).start ≤ T.cost D := T.lookup_size D h _
    have c : nodes (R i).cont ≤ T.cost D := T.lookup_size D h _
    have a : nodes (R i).goal ≤ nodes T.target := h i
    change nodes (R i).obligation ≤ _
    simp only [Request.obligation,Request.trigger,Request.signed,imp,always,eventually,top,nodes]
    split <;> simp only [nodes] <;> omega
  have u := T.u_size h
  change nodes (imp (linearLaw us) (imp (conj (always (body R)) (always T.U)) T.target)) ≤ _
  simp only [linearLaw,imp,always,eventually,top,nodes,testSize,Nat.mul_add] at law z u ⊢
  omega

end Problem
end ATLstar.Opt
