import ATLstarOpt.Objective
namespace ATLstar.Opt
open Formula FineTypes
variable {n : Nat}
local notation "F" => Formula n

noncomputable def scan (xs : List F) (v : Trace n) (k : Nat) : BitVec xs.length := by
  classical
  exact (BitVec.ofBoolListLE (xs.map (fun f => decide (lin v f k)))).cast (by simp)

theorem scan_bit (xs : List F) (v : Trace n) (k) (i : Fin xs.length) :
    (scan xs v k).getLsbD i.val=true ↔ lin v xs[i] k := by
  classical
  simp only [scan,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp [i.isLt]

def cube (xs : List F) (b : BitVec xs.length) : F :=
  andList ((List.finRange xs.length).map fun i => if b.getLsbD i.val then xs[i] else neg xs[i])

theorem cube_iff (xs : List F) (b : BitVec xs.length) (v : Trace n) (k) :
    lin v (cube xs b) k ↔ scan xs v k=b := by
  simp only [cube,lin_and,List.forall_mem_map,List.mem_finRange,forall_const]
  have one (i : Fin xs.length) :
      lin v (if b.getLsbD i.val then xs[i] else neg xs[i]) k ↔
      (scan xs v k).getLsbD i.val=b.getLsbD i.val := by
    have h := scan_bit xs v k i
    cases e : b.getLsbD i.val <;> simp only [↓reduceIte,Bool.false_eq_true,lin] <;> grind
  simp only [one]
  exact ⟨fun h => BitVec.eq_of_getElem_eq (fun j hj => h ⟨j,hj⟩),fun e _ => by rw [e]⟩

def table (as bs : List F) (test : BitVec as.length → BitVec bs.length → Bool) : F := by
  classical
  exact orList ((alphabet as.length).flatMap fun a =>
    ((alphabet bs.length).filter fun b => test a b).map fun b => conj (cube as a) (cube bs b))

theorem table_iff (as bs : List F) (test) (v : Trace n) (k) :
    lin v (table as bs test) k ↔ test (scan as v k) (scan bs v k)=true := by
  classical
  rw [table,lin_or]
  constructor
  · rintro ⟨_,mem,h⟩
    obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    rw [(cube_iff ..).mp h.1,(cube_iff ..).mp h.2]
    exact (List.mem_filter.mp hb).2
  · intro h
    exact ⟨_,List.mem_flatMap.mpr ⟨_,alphabet_mem (scan as v k),List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨alphabet_mem (scan bs v k),h⟩,rfl⟩⟩,
      (cube_iff ..).mpr rfl,(cube_iff ..).mpr rfl⟩

theorem and_ok {P : F → Prop} (topOK : P top) (both : ∀ a b, P a → P b → P (conj a b))
    (fs : List F) (ok : ∀ a ∈ fs, P a) : P (andList fs) := by
  induction fs with
  | nil => exact topOK
  | cons a fs ih =>
    cases fs with
    | nil => exact ok a (by simp)
    | cons b bs => exact both _ _ (ok a (by simp)) (ih fun f h => ok _ (List.mem_cons_of_mem _ h))

theorem table_ok {P : F → Prop} (zero : P bot) (notP : ∀ a, P a → P (neg a))
    (both : ∀ a b, P a → P b → P (conj a b)) (as bs : List F)
    (ha : ∀ a ∈ as, P a) (hb : ∀ b ∈ bs, P b) (test) : P (table as bs test) := by
  have good (xs : List F) (all : ∀ a ∈ xs, P a) (b) : P (cube xs b) := by
    apply and_ok (notP _ zero) both
    intro _ mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    split
    · exact all _ (List.getElem_mem _)
    · exact notP _ (all _ (List.getElem_mem _))
  have any (fs : List F) (ok : ∀ a ∈ fs, P a) : P (orList fs) := by
    induction fs with
    | nil => exact zero
    | cons a fs ih =>
      cases fs with
      | nil => exact ok a (by simp)
      | cons b bs => exact notP _ (both _ _ (notP _ (ok a (by simp)))
          (notP _ (ih fun f h => ok _ (List.mem_cons_of_mem _ h))))
  unfold table
  apply any
  intro _ mem
  obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact both _ _ (good _ ha a) (good _ hb b)

theorem scan_lin (v : Trace n) (xs : List F) (a : F)
    (inc : ∀ f ∈ StrategicGoal.inputs a, f ∈ xs) (k) :
    lin (fun j f => (scan xs v j).getLsbD (xs.idxOf f)=true) a k ↔ lin v a k := by
  have e (j) (f : F) (hf : f ∈ xs) : (scan xs v j).getLsbD (xs.idxOf f)=true ↔ lin v f j := by
    have lt := List.idxOf_lt_length_of_mem hf
    have h : (scan xs v j).getLsbD (xs.idxOf f)=true ↔ lin v xs[xs.idxOf f] j := scan_bit xs v j ⟨_,lt⟩
    rwa [List.getElem_idxOf] at h
  induction a generalizing k with
  | atom | can => exact e _ _ (inc _ (by simp [StrategicGoal.inputs]))
  | bot => rfl
  | nextTime _ ih => exact ih inc _
  | neg _ ih => exact not_congr (ih inc k)
  | conj _ _ ia ib | untilF _ _ ia ib =>
    have ha := ia (fun f h => inc _ (List.mem_append_left _ h))
    have hb := ib (fun f h => inc _ (List.mem_append_right _ h))
    simp only [lin,ha,hb]
end ATLstar.Opt
