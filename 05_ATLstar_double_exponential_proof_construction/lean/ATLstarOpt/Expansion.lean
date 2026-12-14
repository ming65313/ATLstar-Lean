import ATLstarOpt.DoubleBound
import ATLstarOpt.Lines

namespace ATLstar.Opt
open Formula
variable {n m : Nat}
local notation "F" => Formula n

def volume (xs : List F) := (xs.map nodes).sum
def treeWork (c : Option (Clause n)) := match c with
  | none => 0
  | some (ps,a) => volume ps + nodes a

def payload (r : Request n) := nodes r.goal + nodes r.start + nodes r.cont

def dataSize : Instruction n → Nat
  | .base _ a b c => nodes a + nodes b + nodes c
  | .grand a | .necG a | .necA a => nodes a
  | .mp a b => nodes a + nodes b
  | .us us a | .memory us a => us.length + (us.map (fun u => nodes u.2)).sum + nodes a
  | .witness l R => l + ((List.finRange l).map fun i => payload (R i)).sum

theorem sum_entry {α : Type} (xs : List α) (f : α → Nat) (x : α) (h : x∈xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem subst_bound (a : F) (image : Nat → F) (k : Nat) (h : ∀ i,nodes (image i)≤k+1) :
    nodes (a.subst image) ≤ nodes a * (k+1) := by
  induction a with
  | atom i => simpa [subst,nodes] using h i
  | _ => simp only [subst,nodes,Nat.add_mul,Nat.one_mul]; omega

theorem expand_us (us : Updates n) (a : F) (k : Nat) (h : dataSize (.us us a) ≤ k) :
    nodes (a.replace us) ≤ k*(k+1) := by
  simp only [dataSize] at h
  apply Nat.le_trans (subst_bound _ _ k _) (Nat.mul_le_mul_right _ (by omega))
  intro i
  change nodes (match us.find? (fun u => u.1==i) with | some u => u.2 | none => atom i) ≤ _
  split
  · rename_i u eq
    have bound : nodes u.2 ≤ (us.map (fun u => nodes u.2)).sum :=
      sum_entry us (fun x => nodes x.2) u (List.mem_of_find?_eq_some eq)
    omega
  · simp [nodes]

theorem expand_memory (us : Updates n) (a : F) (k : Nat) (h : dataSize (.memory us a)≤k) :
    nodes (memoryCondition us) ≤ 12+k*3+k*(2*k+21) := by
  simp only [dataSize] at h
  have eq : memoryCondition us=conj (initial us) (ag (andList (us.map bitLaw))) := by
    simp [memoryCondition,initial,List.map_map,Function.comp_def]; rfl
  have init : nodes (initial us) ≤ 2+k*3 := by
    apply Nat.le_trans (list_sizes _ 2 _).1 (by simp; omega)
    intro _ mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_refl _
  have laws : nodes (andList (us.map bitLaw)) ≤ 2+k*(2*k+21) := by
    apply Nat.le_trans (list_sizes _ (2*k+20) _).1
    · rw [List.length_map]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · intro _ mem
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
      have le := sum_entry us (fun u => nodes u.2) u hu
      simp only [bitLaw,imp,ax,allPaths,nodes]
      omega
  rw [eq]
  simp only [ag,allPaths,always,eventually,top,nodes]
  omega

theorem expand_ws (R : Family n m) (k : Nat) (h : dataSize (.witness m R)≤k) :
    nodes (comp R) ≤ 2+(k+k*k)*(4*k+11) ∧ nodes (body R) ≤ 2+k*(4*k+20) := by
  simp only [dataSize] at h
  have le (i) : payload (R i) ≤ k :=
    Nat.le_trans (sum_entry _ (fun j => payload (R j)) i (List.mem_finRange i)) (by omega)
  have mk : m≤k := by omega
  constructor
  · apply Nat.le_trans (list_sizes _ (4*k+10) _).1
    · apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      rw [List.length_append]
      apply Nat.add_le_add (by simpa using mk)
      apply Nat.le_trans (flat_bound _ _ m _)
      · simpa using Nat.mul_le_mul mk mk
      · intro i _
        rw [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    · intro _ mem
      rcases List.mem_append.mp mem with e|e
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
        have hi := le i
        unfold payload at hi
        simp only [nodes]; omega
      · obtain ⟨i,_,e⟩ := List.mem_flatMap.mp e
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp e
        have hi := le i; have hj := le j
        unfold payload at hi hj
        simp only [Request.active,disj,nodes]; omega
  · apply Nat.le_trans (list_sizes _ (4*k+19) _).1
    · apply Nat.add_le_add_left
      apply Nat.mul_le_mul_right
      simpa using mk
    · intro _ mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      have hi := le i
      unfold payload at hi
      simp only [Request.obligation,Request.trigger,Request.signed,always,eventually,top,imp,nodes]
      split <;> simp only [nodes] <;> omega

def expansionBound (k : Nat) :=
  100+100*k+k*(k+1)+k*3+k*(2*k+21)+(k+k*k)*(4*k+11)+k*(4*k+20)

set_option maxHeartbeats 1000000 in
theorem expansion_bound (r : Instruction n) (k : Nat) (h : dataSize r ≤ k) :
    treeWork (expand r) ≤ expansionBound k := by
  cases r with
  | us us a =>
    have := expand_us us a k h
    simp only [dataSize] at h
    simp only [expand,ATLstar.expand]; split <;>
      simp [treeWork,volume,expansionBound] <;> omega
  | memory us a =>
    have := expand_memory us a k h
    simp only [dataSize] at h
    simp only [expand,memoryClause]; split <;>
      simp [treeWork,volume,expansionBound,imp,nodes] <;> omega
  | witness m R =>
    obtain ⟨c,b⟩ := expand_ws R k h
    simp only [expand]; split <;>
      simp [treeWork,volume,expansionBound,somePath,allPaths,always,eventually,top,nodes] <;> omega
  | base tag a b c =>
    simp only [dataSize] at h
    cases tag <;>
      simp [expand,allowed,ATLstar.expand,axiomInstance,treeWork,volume,expansionBound,
        always,eventually,top,ax,allPaths,somePath,imp,iffF,disj,andList,nodes] <;>
      try omega
    cases a.isState <;> simp [nodes] <;> omega
  | _ =>
    simp only [dataSize] at h
    simp [expand,ATLstar.expand,treeWork,volume,expansionBound,always,eventually,
      top,allPaths,somePath,imp,iffF,nodes] <;> omega
end ATLstar.Opt
